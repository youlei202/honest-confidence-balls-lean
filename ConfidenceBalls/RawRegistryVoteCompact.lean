module

public import ConfidenceBalls.RawRegistryJointRule
public import ConfidenceBalls.ContactWindowMovingSlack

/-! Compact fitting at a bounded contact layer. At dimension d the
vote uses the design at v=τ and the physical exponent d/τ. The exact
tilted density absorbs all fixed discrepancies in these exponents. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

theorem strong_shape {L η : ℕ→ℝ} (hL : Tendsto L atTop atTop) (h : Tendsto (fun n=>L n*η n) atTop (𝓝 0)) :
    Tendsto η atTop (𝓝 0) ∧ Tendsto (fun n=>L n*|η n|) atTop (𝓝 0) := by
  have inv : Tendsto (fun n=>(L n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hL
  have hn : Tendsto η atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>L n*η n*(L n)⁻¹) atTop (𝓝 0) by simpa only [zero_mul] using h.mul inv).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with n hl;field_simp
  refine ⟨hn,?_⟩
  apply (show Tendsto (fun n=>|L n*η n|) atTop (𝓝 0) by simpa only [abs_zero] using h.abs).congr'
  filter_upwards [hL.eventually_gt_atTop 0] with n hl;rw [abs_mul,abs_of_pos hl]

theorem absorb_prefactor {J : ℕ→ℝ} (hJ : Tendsto J atTop atTop) {K : ℝ} (hK : 0<K) (M : ℝ) :
    ∀ᶠ n in atTop,∀l : ℝ,l-J n≤M→K/√(J n)*exp (-J n)≤exp (-l) := by
  have hroot : Tendsto (fun n=>√(J n)) atTop atTop:=tendsto_sqrt_atTop.comp hJ
  have hc : Tendsto (fun n=>K/√(J n)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hroot
  have hh := hc.mul_const (exp M)
  rw [zero_mul] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with n hn
  intro l hg
  have hmul:=(mul_le_mul_of_nonneg_left (exp_le_exp.mpr hg) (div_nonneg hK.le (sqrt_nonneg _))).trans hn.le
  have H:=mul_le_mul_of_nonneg_right hmul (exp_pos (-l)).le
  rwa [one_mul,mul_assoc,←exp_add,show l-J n+-l= -J n by ring] at H

theorem fittedVote_empty {d n : ℕ} (family : Set (StudyDesign d)) (q : family) {L l τ η D : ℝ}
    (hL : 0≤L) (h : D < |(d:ℝ)-τ*L|) (i j : Fin 2) : fittedVote (n:=n) family q L l τ η D i j := by
  refine ⟨∅,MeasurableSet.empty,fun _ _=>by rw [measure_empty];exact bot_le,?_⟩
  intro p hrel b hb hh _ _
  exact (not_le_of_gt (h.trans_le (le_add_of_nonneg_right (mul_nonneg hL (abs_nonneg _)))) hh).elim

theorem compact_fitted_vote (d n : ℕ→ℕ) (L η : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hη : Tendsto (fun t=>L t*η t) atTop (𝓝 0)) (hn : ∀t,0<n t)
    (C : Set (Full (Fin 2))) (hC : IsCompact C) (hPD : ∀G∈C,G.PosDef) (family : (t : ℕ)→Set (StudyDesign (d t)))
    (hfamily : ∀t,∀p : family t,block p.val∈C) (i j : Fin 2) (hij : i≠j) {D : ℝ} (hD : 0≤D) (a : ℝ) :
    ∀ᶠ t in atTop,∀q : family t,fittedVote (n:=n t) (family t) q (L t) (L t+a) τ (η t) D i j := by
  by_contra! h
  obtain ⟨φ,hφ,hp⟩:=extraction_of_frequently_atTop h
  choose q hf using hp
  let _ : FirstCountableTopology (Full (Fin 2)):=inferInstanceAs (FirstCountableTopology (Option (Fin 2)→Option (Fin 2)→ℝ))
  obtain ⟨G,hGC,ψ,hψ,hconv⟩:=hC.tendsto_subseq (fun t=>hfamily (φ t) (q t))
  let ns:=φ ∘ ψ
  let Q t:=block (q (ψ t)).val
  let A (P : Full (Fin 2)):=MultiFace.diag (diffCov P)
  have hcA : Continuous A:=by unfold A MultiFace.diag diffCov;fun_prop
  have hns : StrictMono ns:=hφ.comp hψ
  have hG:=hPD G hGC
  have hQ t : (Q t).PosDef:=hPD _ (hfamily _ _)
  have pd (P : Full (Fin 2)) (hP : P.PosDef) : (A P).PosDef:=(congruence_posDef hP (delta_injective (ι:=Fin 2))).submatrix (Option.some_injective (Fin 2))
  have hlim : Tendsto (fun t=>A (Q t)) atTop (𝓝 (A G)):=hcA.continuousAt.tendsto.comp hconv
  have hdpos:=pd G hG
  have hdQ : ∀ᶠ t in atTop,(A (Q t)).PosDef:=Eventually.of_forall (fun t=>pd (Q t) (hQ t))
  let T:=threshold G τ i j
  have htpos : 0<T:=(paper_contact_geometry hdpos hτ i j hij).1
  have hthreshold : Tendsto (fun t=>threshold (Q t) τ i j) atTop (𝓝 T):=by
    have h := design_contact_tendsto hτ hdpos i j hij (vs:=fun _ : ℕ=>τ) (Gs:=fun t=>A (Q t))
      tendsto_const_nhds hlim (Eventually.of_forall (fun _=>hτ)) hdQ
    exact continuous_snd.continuousAt.tendsto.comp h
  let E:=D/τ*(T+1)+1+D
  have hE : 0≤E:=by dsimp only [E];positivity
  obtain ⟨K,hK,htails⟩:=moving_contact_tails_slack hdpos hτ i j hij (tendsto_const_nhds (f:=atTop) (x:=τ)) hlim hdQ hE
  let J t:=(d (ns t):ℝ)/τ
  have hdt : Tendsto (fun t=>(d (ns t):ℝ)) atTop atTop:=(SingleLower.dimension_tendsto d L hτ hL hv).comp hns.tendsto_atTop
  have hJ : Tendsto J atTop atTop:=by apply tendsto_atTop.mpr;intro z;exact (hdt.eventually_ge_atTop (z*τ)).mono (fun t ht=>(le_div_iff₀ hτ).mpr ht)
  obtain ⟨hη₀,hηL⟩:=strong_shape hL hη
  have hηabs : Tendsto (fun t=>|η (ns t)|) atTop (𝓝 0):=by simpa only [abs_zero, Function.comp_apply] using (hη₀.comp hns.tendsto_atTop).abs
  have hcost : Tendsto (fun t=>L (ns t)*|η (ns t)| *(2*(T+1))) atTop (𝓝 0):=by
    simpa only [zero_mul, Function.comp_apply] using (hηL.comp hns.tendsto_atTop).mul_const (2*(T+1))
  obtain ⟨t,hcal,hIsize,hL',hJ',hT',hη',herr,ht⟩:=( (absorb_prefactor hJ hK (a+D/τ)).and
    ((hdt.eventually_ge_atTop 8).and ((hns.tendsto_atTop.eventually (hL.eventually_gt_atTop 0)).and
    ((hJ.eventually_gt_atTop 0).and ((hthreshold.eventually (gt_mem_nhds (lt_add_one T))).and
    ((hηabs.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
    ((hcost.eventually (gt_mem_nhds zero_lt_one)).and htails))))))).exists
  apply hf (ψ t)
  let l:=L (ns t)
  let e:=|η (ns t)|
  let Tq:=threshold (Q t) τ i j
  by_cases near : |(d (ns t):ℝ)-τ*l|≤D
  · have eq : (d (ns t):ℝ)=τ*J t:=by dsimp only [J];field_simp
    have dd:=abs_le.mp near
    have dt : 0<d (ns t):=by exact_mod_cast (show 0<(d (ns t):ℝ) by linarith)
    have hdiff : |J t-l|≤D/τ:=by
      have he : J t-l=((d (ns t):ℝ)-τ*l)/τ:=by dsimp only [J];field_simp
      rw [he,abs_div,abs_of_pos hτ];exact div_le_div_of_nonneg_right near hτ.le
    have hcap:=hcal (l+a) (by linarith [((abs_le.mp hdiff).1)])
    obtain ⟨htnom,htcomp⟩:=ht (J t) hJ' (d (ns t)) eq (by linarith only [hIsize,eq])
    apply vote_of_tails (hn (ns t)) _ (q (ψ t)) (hQ t).posSemidef hL' i j (nominalMatrix τ (A (Q t)) i j)
      (H:=J t*cutHeight τ (A (Q t)) i j) (fun u=>(htcomp u).trans hcap)
    intro p hrel b hb hgap u hu
    apply (htnom u ?_).trans hcap
    let Tp:=threshold (block p.val) τ i j
    have hP:=hPD _ (hfamily _ p)
    have hTp : 0<Tp:=(paper_contact_geometry (pd _ hP) hτ i j hij).1
    have hTq : 0<Tq:=(paper_contact_geometry (pd _ (hQ t)) hτ i j hij).1
    have er:=relative_threshold (⟨0,dt⟩:Fin (d (ns t))) hP (hQ t) (relative_abs hrel) (abs_nonneg _)
      (show e<1 from hη'.trans (by norm_num)) hτ i j hij
    change |Tq-Tp|≤e*Tp at er
    change Tq<T+1 at hT'
    change e<1/2 at hη'
    have hmax : Tp≤2*(T+1):=by
      have hlower:=(abs_le.mp er).1
      linarith only [hT',hlower,mul_lt_mul_of_pos_right hη' hTp]
    have hdesign : l*(Tq-Tp)≤1:=by
      have hle:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans er) hL'.le
      have hmax':=mul_le_mul_of_nonneg_left hmax (mul_nonneg hL'.le (abs_nonneg (η (ns t))))
      change l*e*(2*(T+1))<1 at herr
      change l*e*Tp≤l*e*(2*(T+1)) at hmax'
      linarith only [hle,hmax',herr]
    have hscale : (J t-l)*Tq≤D/τ*(T+1):=mul_le_mul (abs_le.mp hdiff).2 hT'.le hTq.le (div_nonneg hD hτ.le)
    have hlayer : l*(Tp-b)≤D:=by
      have hh:=mul_le_mul_of_nonneg_left (neg_le_abs (b-Tp)) hL'.le
      change |(d (ns t):ℝ)-τ*l|+l*|b-Tp|≤D at hgap
      linarith only [hh,hgap,abs_nonneg ((d (ns t):ℝ)-τ*l)]
    change J t*Tq-E≤GaussianNorm.normSq u
    rw [hu]
    dsimp only [E]
    linarith only [hdesign,hscale,hlayer]
  · exact fittedVote_empty _ _ hL'.le (lt_of_not_ge near) i j

end
end ConfidenceBalls.Raw.Registry
