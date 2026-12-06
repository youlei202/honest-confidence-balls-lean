module

public import ConfidenceBalls.RawRegistryOracleBridge
public import ConfidenceBalls.RawRegistryDesignMetric

/-! Compactness upgrades the local Gaussian experiment comparison to a
simultaneous guarantee at every fitted design and every nearby true
design. The fitted rules are chosen without knowing the true covariance. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def fittedOracle {d n : ℕ} (family : Set (StudyDesign d)) (q : family) (L l τ η ε : ℝ) (i : Fin 2) : Prop :=
  ∃ K : Experiment.Rule (V (d*3)) (V d),IsMarkovKernel K ∧
    Experiment.valid (fun t=>physicalReference (meanVector t) q.val.factor.toContinuousLinearMap n) Prod.fst K
      (nominal (freeFace i)) ⊤ (SingleLower.ee (-l)) ∧
    ∀p : family,RelativeShape p.val.factor q.val.factor η→∀b≥0,
      Experiment.valid (fun t=>physicalReference (meanVector t) q.val.factor.toContinuousLinearMap n) Prod.fst K
        (rawShell d (n:ℝ) L i b) (ENNReal.ofReal (√(L*(oneProgram (diffCov (block p.val)) τ b i+ε)/(n:ℝ)))) (SingleLower.ee (-l))

theorem compact_fitted_oracle (d n : ℕ→ℕ) (L l η : ℕ→ℝ) {τ lo top : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hr : Tendsto (fun t=>l t/L t) atTop (𝓝 1)) (hbig : ∀ᶠ n in atTop,L n≤l n) (hη : Tendsto η atTop (𝓝 0)) (hn : ∀t,0<n t)
    (C : Set (Full (Fin 2))) (hC : IsCompact C) (hPD : ∀G∈C,G.PosDef) (family : (t : ℕ)→Set (StudyDesign (d t)))
    (hfamily : ∀t,∀p : family t,block p.val∈C) (hlo : 0<lo) (hshape : ∀t,∀p : family t,BoundedStudy p.val lo top)
    (i : Fin 2) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ t in atTop,∀q : family t, fittedOracle (n:=n t) (family t) q (L t) (l t) τ (η t) ε i := by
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
  obtain ⟨K,hK,hcov,hw⟩:=oracle_on_neighborhood (d∘ns) (fun t=>(n (ns t):ℝ)) (L∘ns) (l∘ns) a c Q hτ (hL.comp hns.tendsto_atTop)
    (hv.comp hns.tendsto_atTop) (hr.comp hns.tendsto_atTop) (hns.tendsto_atTop.eventually hbig) (fun t=>by exact_mod_cast hn (ns t)) ha hc (fun t=>by dsimp only [a];linarith [hepos t])
    hG (fun t=>(hQ t).posSemidef) hactive i
  have hall:=hw ε hε
  have hdpos : ∀ᶠ t in atTop,0<d (ns t):=by
    have hh:=(SingleLower.dimension_tendsto d L hτ hL hv).comp hns.tendsto_atTop
    filter_upwards [hh.eventually_gt_atTop 0] with t ht
    change (0:ℝ)<(d (ns t):ℝ) at ht
    exact_mod_cast ht
  obtain ⟨t,hcov',hall',hdt⟩:=(hcov.and (hall.and hdpos)).exists
  apply hf (ψ t)
  let _:=hK t
  refine ⟨vectorRule (K t),inferInstance,vector_valid (hn (ns t)) _ (hQ t).posSemidef _ _ _ _ hcov',?_⟩
  intro p hrel B hB
  have hp':=(hPD _ (hfamily _ p))
  have hs:=relative_block (⟨0,hdt⟩:Fin (d (ns t))) hp'.isHermitian (hQ t).isHermitian (relative_abs hrel)
  have hnear:=true_floor (abs_nonneg (η (ns t))) (hsl t).1 hs.2
  exact vector_valid (hn (ns t)) _ (hQ t).posSemidef _ _ _ _ (hall' B hB _ hp' hnear)

end
end ConfidenceBalls.Raw.Registry
