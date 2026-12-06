module

public import ConfidenceBalls.RawRegistryKnownDesign

/-! Known-face reports, honest at every allowed length and efficient
throughout nearby covariance shapes on the physical measurement scale. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

theorem oracle_physical_ball (d : ℕ→ℕ) (N L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i : Fin 2) :
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (V (d n)), (∀n,IsMarkovKernel (k n)) ∧
      (∀n,Experiment.valid (original ((N n)⁻¹•Γ)) Prod.fst (k n) (nominal (freeFace i)) ⊤ (SingleLower.ee (-L n))) ∧
      ∀ε>0,∀ᶠ n in atTop,∀b≥0,Experiment.valid (original ((N n)⁻¹•Γ)) Prod.fst (k n) (rawShell (d n) (N n) (L n) i b)
        (ENNReal.ofReal (√(L n*(oneProgram (diffCov Γ) τ b i+ε)/N n))) (SingleLower.ee (-L n)) := by
  let G:=diffCov Γ
  have hG : G.PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  obtain ⟨K,hK,hcov,hw⟩:=Revealed.known_rule d L hτ hL hv hG i
  let c n:=√((N n)⁻¹)
  have hc n : 0<c n:=sqrt_pos.mpr (inv_pos.mpr (hN n))
  have hs n : (c n)^2=(N n)⁻¹:=sq_sqrt (inv_nonneg.mpr (hN n).le)
  refine ⟨fun n=>originalRule (scaledKernel (c n) (K n)),fun n=>by let _:=hK n;infer_instance,?_,?_⟩
  · intro n
    apply original_valid (hΓ.posSemidef.smul (inv_nonneg.mpr (hN n).le))
    rw [diff_precision Γ (hN n)]
    have hh:=scale_valid hG.posSemidef (hc n) (K n) (nominal (freeFace i)) ⊤ _ (fun s h=>scale_nominal _ _ s h)
      (by simpa only [Revealed.singleton_cover (σ:=Fin (d n)) i] using hcov n)
    rwa [ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (hc n))] at hh
  · intro ε hε
    filter_upwards [hw ε hε] with n hn
    intro b hb
    apply original_valid (hΓ.posSemidef.smul (inv_nonneg.mpr (hN n).le))
    rw [diff_precision Γ (hN n)]
    have hh:=scale_label_valid hG.posSemidef (hc n) (K n) (freeFace i) (L n) (spike b (registry i)) _ _ (hn b hb)
    have he : c n*√(L n*(oneProgram G τ b i+ε))=√(L n*(oneProgram G τ b i+ε)/N n):=by rw [div_eq_inv_mul,sqrt_mul (inv_nonneg.mpr (hN n).le)]
    rw [← ENNReal.ofReal_mul (hc n).le,he] at hh
    change Experiment.valid (model ((c n)^2•G)) Prod.fst _ (nominal (freeFace i)∩Prod.snd ⁻¹' physicalOrbit _ _ ((N n)⁻¹•spike b (registry i))) _ _
    rwa [← hs n]

theorem oracle_on_neighborhood (d : ℕ→ℕ) (N L l a c : ℕ→ℝ) (S : ℕ→Full (Fin 2)) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    (hr : Tendsto (fun n=>l n/L n) atTop (𝓝 1)) (hbig : ∀ᶠ n in atTop,L n≤l n) (hN : ∀n,0<N n)
    (ha : Tendsto a atTop (𝓝 1)) (hc : Tendsto c atTop (𝓝 1)) (ha₀ : ∀n,0<a n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (hS : ∀n,(S n).PosSemidef)
    (hup : ∀ᶠ n in atTop,(a n•Γ-S n).PosSemidef ∧ c n≤a n) (i : Fin 2) :
    ∃ K : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (V (d n)),(∀n,IsMarkovKernel (K n)) ∧
      (∀ᶠ n in atTop,Experiment.valid (original ((N n)⁻¹•S n)) Prod.fst (K n) (nominal (freeFace i)) ⊤ (SingleLower.ee (-l n))) ∧
      ∀ε>0,∀ᶠ n in atTop,∀b≥0,∀P : Full (Fin 2),P.PosDef→(P-c n•Γ).PosSemidef→
        Experiment.valid (original ((N n)⁻¹•S n)) Prod.fst (K n) (rawShell (d n) (N n) (L n) i b)
          (ENNReal.ofReal (√(L n*(oneProgram (diffCov P) τ b i+ε)/N n))) (SingleLower.ee (-l n)) := by
  let G:=diffCov Γ
  have hG : G.PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  let N' n:=N n/a n
  obtain ⟨hl,hd⟩:=level_limits hL hr
  have hv' : Tendsto (fun n=>(d n:ℝ)/l n) atTop (𝓝 τ):=by
    have H:=hv.mul hd;rw [mul_one] at H
    apply H.congr';filter_upwards [hL.eventually_gt_atTop 0] with n hn;field_simp
  obtain ⟨K,hK,hcov,hw⟩:=oracle_physical_ball d N' l hτ hl hv' (fun n=>div_pos (hN n) (ha₀ n)) hΓ i
  let Z n:=(N' n)⁻¹•Γ-(N n)⁻¹•S n
  let out n:=K n ∘ₖ inflate (Z n)
  have he (n : ℕ) : Z n=(N n)⁻¹•(a n•Γ-S n):=by
    dsimp only [Z,N'];rw [smul_sub,smul_smul,show (N n/a n)⁻¹=(N n)⁻¹*a n by field_simp]
  have lift (n : ℕ) (hs : (a n•Γ-S n).PosSemidef) (A : Set (State (Fin (d n)) (Fin 2))) (r : ℝ≥0∞)
      (h : Experiment.valid (original ((N' n)⁻¹•Γ)) Prod.fst (K n) A r (SingleLower.ee (-l n))) :
      Experiment.valid (original ((N n)⁻¹•S n)) Prod.fst (out n) A r (SingleLower.ee (-l n)) := by
    have hc' : (Z n).PosSemidef:=he n ▸ hs.smul (inv_nonneg.mpr (hN n).le)
    exact inflation_valid ((hS n).smul (inv_nonneg.mpr (hN n).le)) hc' (K n) A r _ h
  refine ⟨out,fun n=>by let _:=hK n;infer_instance,hup.mono (fun n h=>lift n h.1 _ _ (hcov n)),?_⟩
  intro ε hε
  let r n:=a n*(l n/L n)
  let T:=Revealed.pairBound G τ i
  have hr' : Tendsto r atTop (𝓝 1):=by simpa only [one_mul] using ha.mul hr
  have hsmall : Tendsto (fun n=>|r n-c n| *|T|+r n*(ε/4)) atTop (𝓝 (ε/4)):=by
    simpa only [sub_self,abs_zero,zero_mul,one_mul,zero_add] using (((hr'.sub hc).abs.mul_const |T|).add (hr'.mul_const (ε/4)))
  filter_upwards [hw (ε/4) (by linarith),hup,hc.eventually (lt_mem_nhds one_pos),hL.eventually_gt_atTop 0,hl.eventually_gt_atTop 0,hbig,
    hsmall.eventually (gt_mem_nhds (show ε/4<ε by linarith))] with n hn hs hcpos hlpos hlpos' hlevel hgap
  intro b hb P hP hlow
  let x:=L n/l n*(b/a n)
  have haB : 0≤b/a n:=div_nonneg hb (ha₀ n).le
  have hx : 0≤x:=mul_nonneg (div_nonneg hlpos.le hlpos'.le) haB
  have hxc : x≤b/c n:=(mul_le_of_le_one_left haB ((div_le_one hlpos').mpr hlevel)).trans
    (div_le_div_of_nonneg_left hb hcpos hs.2)
  have hh:=lift n hs.1 _ _ (hn x hx)
  rw [scalar_shape_shell (d n) (hN n) (ha₀ n) (L n) i b,scaled_shell (d n) (div_pos (hN n) (ha₀ n)) hlpos hlpos']
  apply Experiment.valid_mono hh subset_rfl
  let W:=oneProgram G τ x i
  have hcap:=oracle_program_cap hG hτ hx i
  have htarget:=(mul_le_mul_of_nonneg_left (oracle_program_mono hG hτ hx hxc i) hcpos.le).trans
    (oracle_design_lower hΓ hP hcpos hlow hτ hb i)
  have hprod : (r n-c n)*W≤|r n-c n| *|T|:=mul_le_mul (le_abs_self _) (hcap.2.trans (le_abs_self _)) hcap.1 (abs_nonneg _)
  have hsum : r n*(W+ε/4)≤oneProgram (diffCov P) τ b i+ε:=by
    change c n*W≤_ at htarget
    linarith only [htarget,hprod,hgap]
  apply ENNReal.ofReal_le_ofReal (sqrt_le_sqrt ?_)
  have rr:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hlpos.le) (hN n).le
  change l n*(W+ε/4)/(N n/a n)≤_
  rwa [show L n*(r n*(W+ε/4))/N n=l n*(W+ε/4)/(N n/a n) by dsimp only [r];field_simp] at rr

end
end ConfidenceBalls.Raw.Registry
