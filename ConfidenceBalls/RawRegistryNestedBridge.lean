module

public import ConfidenceBalls.RawRegistryDesign
public import ConfidenceBalls.RawRegistryCalibrated

/-! A rule for a fixed limiting covariance can be used along an arbitrary
convergent sequence of fitted covariances. Gaussian noise inflation
preserves the unknown bias, and a covariance lower bound controls all
true-design nested targets at once. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

theorem neighborhood_witness (d : ℕ→ℕ) (N L l a c : ℕ→ℝ) (S : ℕ→Full (Fin 2)) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    (hr : Tendsto (fun n=>l n/L n) atTop (𝓝 1)) (hN : ∀n,0<N n)
    (ha : Tendsto a atTop (𝓝 1)) (hc : Tendsto c atTop (𝓝 1)) (ha₀ : ∀n,0<a n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (hS : ∀n,(S n).PosSemidef)
    (hup : ∀ᶠ n in atTop,(a n•Γ-S n).PosSemidef ∧ c n≤a n) (i j : Fin 2) (hij : i≠j) :
    ∃ K : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (V (d n)),(∀n,IsMarkovKernel (K n)) ∧
      (∀ᶠ n in atTop,Experiment.valid (original ((N n)⁻¹•S n)) Prod.fst (K n) (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-l n))) ∧
      (∀u : Bool, let k:=LabelSelection.selected u i j; let f:=LabelSelection.selected (!u) i j
        ∀ε>0, ∀ᶠ n in atTop, ∀B≥0,∀P : Full (Fin 2),P.PosDef→(P-c n•Γ).PosSemidef→
          Experiment.valid (original ((N n)⁻¹•S n)) Prod.fst (K n) (rawPrefix (d n) (N n) (L n) k B)
            (ENNReal.ofReal (√(L n*(envelope (diffCov P) τ B k f+ε)/N n))) (SingleLower.ee (-l n))) ∧
      ∀u : Bool, let k:=LabelSelection.selected u i j; let f:=LabelSelection.selected (!u) i j
        ∀b : ℕ→ℝ,(∀n,0≤b n)→∀W,calibratedTarget (diffCov Γ) d L l b τ k f W→∀ε>0, ∀ᶠ n in atTop,
          Experiment.valid (original ((N n)⁻¹•S n)) Prod.fst (K n) (rawShell (d n) (N n/a n) (L n) k (b n))
            (ENNReal.ofReal (√(L n*(W+ε)/(N n/a n)))) (SingleLower.ee (-l n)) := by
  let G:=diffCov Γ
  have hG : G.PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  let N' n:=N n/a n
  obtain ⟨K,hK,hcov,hw⟩:=calibrated_reference_ball d N' L l hτ hL hv hr (fun n=>div_pos (hN n) (ha₀ n)) hΓ i j hij
  let Z n:=(N' n)⁻¹•Γ-(N n)⁻¹•S n
  let out n:=K n ∘ₖ inflate (Z n)
  have he (n : ℕ) : Z n=(N n)⁻¹•(a n•Γ-S n):=by
    dsimp only [Z,N'];rw [smul_sub,smul_smul,show (N n/a n)⁻¹=(N n)⁻¹*a n by field_simp]
  have lift (n : ℕ) (hs : (a n•Γ-S n).PosSemidef) (A : Set (State (Fin (d n)) (Fin 2))) (r : ℝ≥0∞)
      (h : Experiment.valid (original ((N' n)⁻¹•Γ)) Prod.fst (K n) A r (SingleLower.ee (-l n))) :
      Experiment.valid (original ((N n)⁻¹•S n)) Prod.fst (out n) A r (SingleLower.ee (-l n)) := by
    have hc' : (Z n).PosSemidef:=he n ▸ hs.smul (inv_nonneg.mpr (hN n).le)
    exact inflation_valid ((hS n).smul (inv_nonneg.mpr (hN n).le)) hc' (K n) A r _ h
  refine ⟨out,fun n=>by let _:=hK n;infer_instance,?_,?_,?_⟩
  · exact hup.mono fun n h=>lift n h.1 _ _ (hcov n)
  · intro u;dsimp only
    let k:=LabelSelection.selected u i j
    let f:=LabelSelection.selected (!u) i j
    have hne : k≠f:=by cases u;exact hij;exact hij.symm
    intro ε hε
    let T:=configurationBound G τ
    have ht : Tendsto (fun n=>|a n-c n| *|T|+a n*(ε/4)) atTop (𝓝 (ε/4)):=by
      simpa only [sub_self,abs_zero,zero_mul,one_mul,zero_add] using (((ha.sub hc).abs.mul_const |T|).add (ha.mul_const (ε/4)))
    filter_upwards [(hw u).2 (ε/4) (by linarith),hup,hc.eventually (lt_mem_nhds one_pos),hL.eventually_gt_atTop 0,
      ht.eventually (gt_mem_nhds (show ε/4<ε by linarith))] with n hn hs hcpos hl hsmall
    intro B hB P hp hlow
    have hB' : 0≤B/a n:=div_nonneg hB (ha₀ n).le
    have hv':=hn (B/a n) hB'
    have hstat:=lift n hs.1 _ _ hv'
    rw [scalar_shape_prefix (d n) (hN n) (ha₀ n) (L n) k B]
    apply Experiment.valid_mono hstat subset_rfl
    apply ENNReal.ofReal_le_ofReal (sqrt_le_sqrt ?_)
    let W:=envelope G τ (B/a n) k f
    have hwcap:=envelope_cap hG hτ hB' k f
    have hlow':=envelope_dominates (hΓ.smul hcpos) hp hlow hτ hB k f hne
    rw [envelope_shape hΓ hcpos hτ hB k f hne] at hlow'
    have hmono : W≤envelope G τ (B/c n) k f:=envelope_mono hG hτ hB' (div_le_div_of_nonneg_left hB hcpos hs.2) k f
    have hscale : c n*W≤envelope (diffCov P) τ B k f:=(mul_le_mul_of_nonneg_left hmono hcpos.le).trans hlow'
    have hprod : (a n-c n)*W≤|a n-c n| *|T|:=mul_le_mul (le_abs_self _) (hwcap.2.trans (le_abs_self _)) hwcap.1 (abs_nonneg _)
    have hgap : a n*(W+ε/4)≤envelope (diffCov P) τ B k f+ε:=by linarith only [hprod,hsmall,hscale]
    have hrad:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap hl.le) (hN n).le
    change L n*(W+ε/4)/(N n/a n)≤_
    rwa [show L n*(a n*(W+ε/4))/N n=L n*(W+ε/4)/(N n/a n) by field_simp] at hrad

  · intro u;dsimp only
    intro b hb W hm ε hε
    filter_upwards [hup,(hw u).1 b hb W hm ε hε] with n hh hvalid
    exact lift n hh.1 _ _ hvalid

theorem nested_on_neighborhood (d : ℕ→ℕ) (N L l a c : ℕ→ℝ) (S : ℕ→Full (Fin 2)) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    (hr : Tendsto (fun n=>l n/L n) atTop (𝓝 1)) (hN : ∀n,0<N n)
    (ha : Tendsto a atTop (𝓝 1)) (hc : Tendsto c atTop (𝓝 1)) (ha₀ : ∀n,0<a n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (hS : ∀n,(S n).PosSemidef)
    (hup : ∀ᶠ n in atTop,(a n•Γ-S n).PosSemidef ∧ c n≤a n) (i j : Fin 2) (hij : i≠j) :
    ∃ K : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (V (d n)),(∀n,IsMarkovKernel (K n)) ∧
      (∀ᶠ n in atTop,Experiment.valid (original ((N n)⁻¹•S n)) Prod.fst (K n) (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-l n))) ∧
      ∀u : Bool, let k:=LabelSelection.selected u i j; let f:=LabelSelection.selected (!u) i j
        ∀ε>0, ∀ᶠ n in atTop, ∀B≥0,∀P : Full (Fin 2),P.PosDef→(P-c n•Γ).PosSemidef→
          Experiment.valid (original ((N n)⁻¹•S n)) Prod.fst (K n) (rawPrefix (d n) (N n) (L n) k B)
            (ENNReal.ofReal (√(L n*(envelope (diffCov P) τ B k f+ε)/N n))) (SingleLower.ee (-l n)) := by
  obtain ⟨K,hK,hh,hn,_⟩:=neighborhood_witness d N L l a c S hτ hL hv hr hN ha hc ha₀ hΓ hS hup i j hij
  exact ⟨K,hK,hh,hn⟩

end
end ConfidenceBalls.Raw.Registry
