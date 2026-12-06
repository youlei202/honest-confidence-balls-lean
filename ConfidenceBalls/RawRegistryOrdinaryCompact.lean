module

public import ConfidenceBalls.RawRegistryOrdinaryBridge
public import ConfidenceBalls.RawRegistryDesignMetric

/-! Compactness upgrades the local Gaussian experiment comparison to a
simultaneous guarantee at every fitted design and every nearby true
design. The fitted rules are chosen without knowing the true covariance. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def fittedOrdinary {d n : ℕ} (family : Set (StudyDesign d)) (q : family) (L l τ η s ε : ℝ) (i j : Fin 2) : Prop :=
  ∃ K : Experiment.Rule (V (d*3)) (V d),IsMarkovKernel K ∧
    Experiment.valid (fun t=>physicalReference (meanVector t) q.val.factor.toContinuousLinearMap n) Prod.fst K
      (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-l)) ∧
    ∀p : family, RelativeShape p.val.factor q.val.factor η → ∀u : Bool,
      (∀B≥0,Experiment.valid (fun t=>physicalReference (meanVector t) q.val.factor.toContinuousLinearMap n) Prod.fst K
        (rawPrefix d (n:ℝ) L (LabelSelection.selected u i j) B)
        (ENNReal.ofReal (√(L*(envelope (diffCov (block p.val)) τ B (LabelSelection.selected u i j) (LabelSelection.selected (!u) i j)+ε)/(n:ℝ)))) (SingleLower.ee (-l))) ∧
      ∀b≥0,s≤|b-threshold (block p.val) τ (LabelSelection.selected u i j) (LabelSelection.selected (!u) i j)|→
        Experiment.valid (fun t=>physicalReference (meanVector t) q.val.factor.toContinuousLinearMap n) Prod.fst K
          (rawShell d (n:ℝ) L (LabelSelection.selected u i j) b)
          (ENNReal.ofReal (√(L*(closedCurve (diffCov (block p.val)) τ b (LabelSelection.selected u i j) (LabelSelection.selected (!u) i j)+ε)/(n:ℝ)))) (SingleLower.ee (-l))

theorem compact_fitted_ordinary (d n : ℕ→ℕ) (L l η : ℕ→ℝ) {τ lo top : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hr : Tendsto (fun t=>l t/L t) atTop (𝓝 1)) (hη : Tendsto η atTop (𝓝 0)) (hn : ∀t,0<n t)
    (C : Set (Full (Fin 2))) (hC : IsCompact C) (hPD : ∀G∈C,G.PosDef) (family : (t : ℕ)→Set (StudyDesign (d t)))
    (hfamily : ∀t,∀p : family t,block p.val∈C) (hlo : 0<lo) (hshape : ∀t,∀p : family t,BoundedStudy p.val lo top)
    (i j : Fin 2) (hij : i≠j) {s ε : ℝ} (hs₀ : 0<s) (hε : 0<ε) :
    ∀ᶠ t in atTop,∀q : family t, fittedOrdinary (n:=n t) (family t) q (L t) (l t) τ (η t) s ε i j := by
  by_contra! h
  obtain ⟨φ,hφ,hp⟩:=extraction_of_frequently_atTop h
  choose q hf using hp
  let _ : FirstCountableTopology (Full (Fin 2)):=inferInstanceAs (FirstCountableTopology (Option (Fin 2)→Option (Fin 2)→ℝ))
  obtain ⟨G,hGC,ψ,hψ,hconv⟩:=hC.tendsto_subseq (fun t=>hfamily (φ t) (q t))
  let ns:=φ ∘ ψ
  let Q t:=block (q (ψ t)).val
  have hns : StrictMono ns:=hφ.comp hψ
  have hG:=hPD G hGC
  have hh : Tendsto Q atTop (𝓝 G):=hconv
  have hflo:=limit_floor hh (fun t=>study_floor (q (ψ t)).val (hshape _ _))
  let e t:=3*gap (Q t) G/lo
  let a t:=1+e t
  let c t:=(1-e t)/(1+|η (ns t)|)
  have he : Tendsto e atTop (𝓝 0):=by simpa only [mul_zero,zero_div] using ((gap_limit hh).const_mul 3).div_const lo
  have ha : Tendsto a atTop (𝓝 1):=by simpa only [add_zero] using he.const_add 1
  have heη : Tendsto (fun t=>|η (ns t)|) atTop (𝓝 0):=by simpa only [abs_zero,Function.comp_apply] using (hη.comp hns.tendsto_atTop).abs
  have hc : Tendsto c atTop (𝓝 1):=by
    have H:=((tendsto_const_nhds (x:=(1:ℝ))).sub he).div (heη.const_add 1) (by norm_num)
    rw [sub_zero,add_zero,div_one] at H
    exact H.congr (fun _=>rfl)
  have hepos t : 0≤e t:=div_nonneg (mul_nonneg (by norm_num) (gap_nonneg _ _)) hlo.le
  have hQ t : (Q t).PosDef:=hPD _ (hfamily _ _)
  have hsl t := close_sandwich hG.isHermitian (hQ t).isHermitian hlo hflo
  have hactive : ∀ᶠ t in atTop,(a t•G-Q t).PosSemidef ∧ c t≤a t := by
    refine Eventually.of_forall fun t=>⟨(hsl t).2,?_⟩
    have hhη : 0<1+|η (ns t)|:=by positivity
    apply (div_le_iff₀ hhη).mpr
    change 1-e t≤(1+e t)*(1+|η (ns t)|)
    nlinarith only [hepos t,abs_nonneg (η (ns t)),mul_nonneg (hepos t) (abs_nonneg (η (ns t)))]
  obtain ⟨K,hK,hcov,hw,hpoint⟩:=ordinary_on_neighborhood (d∘ns) (fun t=>(n (ns t):ℝ)) (L∘ns) (l∘ns) a c Q hτ (hL.comp hns.tendsto_atTop)
    (hv.comp hns.tendsto_atTop) (hr.comp hns.tendsto_atTop) (fun t=>by exact_mod_cast hn (ns t)) ha hc (fun t=>by dsimp only [a];linarith [hepos t])
    hG (fun t=>(hQ t).posSemidef) hactive i j hij
  have hall:=eventually_all.mpr (fun u:Bool=>hw u ε hε)
  have hdpos : ∀ᶠ t in atTop,0<d (ns t):=by
    have hh:=(SingleLower.dimension_tendsto d L hτ hL hv).comp hns.tendsto_atTop
    filter_upwards [hh.eventually_gt_atTop 0] with t ht
    change (0:ℝ)<(d (ns t):ℝ) at ht
    exact_mod_cast ht
  have hpts:=eventually_all.mpr (fun u:Bool=>hpoint u _ (half_pos hs₀) ε hε)
  have changeT (u : Bool) : ∀ᶠ t in atTop,∀p : family (ns t),RelativeShape p.val.factor (q (ψ t)).val.factor (η (ns t))→
      |threshold (block p.val) τ (LabelSelection.selected u i j) (LabelSelection.selected (!u) i j)-threshold G τ (LabelSelection.selected u i j) (LabelSelection.selected (!u) i j)|≤s/2 := by
    let k:=LabelSelection.selected u i j
    let f:=LabelSelection.selected (!u) i j
    have hne : k≠f:=by cases u;exact hij;exact hij.symm
    let T:=threshold G τ k f
    have hT : 0<T:=(paper_contact_geometry ((congruence_posDef hG (delta_injective (ι:=Fin 2))).submatrix (Option.some_injective (Fin 2))) hτ k f hne).1
    have small : Tendsto (fun t=>(e t+4*|η (ns t)|)*T) atTop (𝓝 0):=by simpa only [mul_zero,add_zero,zero_mul] using (he.add (heη.const_mul 4)).mul_const T
    filter_upwards [hdpos,he.eventually (gt_mem_nhds zero_lt_one),heη.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      small.eventually (gt_mem_nhds (half_pos hs₀))] with t hd hev hnoise hsmall
    intro p hab
    let Tq:=threshold (Q t) τ k f
    let Tp:=threshold (block p.val) τ k f
    obtain ⟨hql,hqu⟩:=threshold_sandwich hG (hQ t) (hsl t).1 (hsl t).2 (hepos t) hev hτ k f hne
    have hp:=hPD _ (hfamily _ p)
    have hqabs:=relative_threshold (⟨0,hd⟩:Fin (d (ns t))) hp (hQ t) (relative_abs hab) (abs_nonneg _) (by linarith) hτ k f hne
    change |Tq-Tp|≤|η (ns t)| *Tp at hqabs
    change (1-e t)*T≤Tq at hql
    change Tq≤(1+e t)*T at hqu
    have hTp : 0<Tp:=(paper_contact_geometry ((congruence_posDef hp (delta_injective (ι:=Fin 2))).submatrix (Option.some_injective (Fin 2))) hτ k f hne).1
    have absq : |Tq-T|≤e t*T:=abs_le.mpr ⟨by linarith,by linarith⟩
    have tmax : Tp≤4*T:=by
      have hh:=(abs_le.mp hqabs).1
      have h1:=mul_lt_mul_of_pos_right hnoise hTp
      have h2:=mul_lt_mul_of_pos_right hev hT
      linarith only [hh,h1,h2,hqu]
    change |Tp-T|≤s/2
    have triangle:=abs_sub_le Tp Tq T
    rw [abs_sub_comm Tp Tq] at triangle
    have mulb:=mul_le_mul_of_nonneg_left tmax (abs_nonneg (η (ns t)))
    change (e t+4*|η (ns t)|)*T<s/2 at hsmall
    linarith only [absq,hqabs,triangle,mulb,hsmall]
  have hTs:=eventually_all.mpr changeT
  obtain ⟨t,hcov',hall',hdt,hpts',hTs'⟩:=(hcov.and (hall.and (hdpos.and (hpts.and hTs)))).exists
  apply hf (ψ t)
  let _:=hK t
  refine ⟨vectorRule (K t),inferInstance,vector_valid (hn (ns t)) _ (hQ t).posSemidef _ _ _ _ hcov',?_⟩
  intro p hrel u
  have hp':=(hPD _ (hfamily _ p))
  have hs:=relative_block (⟨0,hdt⟩:Fin (d (ns t))) hp'.isHermitian (hQ t).isHermitian (relative_abs hrel)
  have hnear:=true_floor (abs_nonneg (η (ns t))) (hsl t).1 hs.2
  constructor
  · intro B hB
    exact vector_valid (hn (ns t)) _ (hQ t).posSemidef _ _ _ _ (hall' u B hB _ hp' hnear)
  · intro b hb hdist
    let k:=LabelSelection.selected u i j
    let f:=LabelSelection.selected (!u) i j
    have hdist' : s/2≤|b-threshold G τ k f|:=by
      have H:=abs_sub_le b (threshold G τ k f) (threshold (block p.val) τ k f)
      rw [abs_sub_comm (threshold G τ k f)] at H
      have hnear':=hTs' u p hrel
      change |threshold (block p.val) τ k f-threshold G τ k f|≤s/2 at hnear'
      change s≤|b-threshold (block p.val) τ k f| at hdist
      linarith only [H,hnear',hdist]
    exact vector_valid (hn (ns t)) _ (hQ t).posSemidef _ _ _ _ (hpts' u b hb hdist' _ hp' hnear)

end
end ConfidenceBalls.Raw.Registry
