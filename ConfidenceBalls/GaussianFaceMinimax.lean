module

public import ConfidenceBalls.GaussianFaceRadius

/-! The many-study minimax limit for the original Gaussian observations,
with arbitrary precision and arbitrary sequences of physical dimensions.
The cutoff drops out by uniqueness of the limit. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem sharp_nonnegative {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (J : Finset ι)
    {τ cut : ℝ} (hτ : 0<τ) : 0≤sharp G F J τ cut := by
  obtain ⟨b,hb⟩:=exists_safeCut τ (hG.diag_pos (i := none))
  rw [← frontier_eq_sharp hG F J hτ hb]
  exact frontier_nonneg _ _ _ _ _ _

theorem radius_limit (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (J : Finset ι) (hJ : ∃ A∈F,A⊆J)
    {cut : ℝ} (hs : ∀j,safeCut τ (G (some j) (some j)) cut) :
    Tendsto (fun n=>(faceRadius G F J (d n) (L n)).toReal^2/L n) atTop (𝓝 (sharp G F J τ cut)) := by
  let s:=sharp G F J τ cut
  let R (n : ℕ):=faceRadius G F J (d n) (L n)
  have hs0 : 0≤s := sharp_nonnegative hG F J hτ
  have hf : ∀ᶠ n in atTop,R n≠⊤ :=
    (upper_radius_eventually d L hτ hL hv hG F J hJ hs zero_lt_one).mono
      (fun _ h=>ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    change c<s at hc
    by_cases h0 : c<0
    · filter_upwards [hL.eventually_gt_atTop 0] with n hl
      exact h0.trans_le (div_nonneg (sq_nonneg _) hl.le)
    obtain ⟨b,hcb,hbs⟩:=exists_between hc
    have hb : 0≤b := (le_of_not_gt h0).trans hcb.le
    filter_upwards [hL.eventually_gt_atTop 0,hf,lower_radius_eventually d L hτ hL hv hG F J hJ hb hbs] with n hn hfin hlow
    have hr:=ENNReal.toReal_mono hfin hlow
    rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hr
    have hsq:=(sq_le_sq₀ (sqrt_nonneg _) ENNReal.toReal_nonneg).mpr hr
    rw [sq_sqrt (mul_nonneg hn.le hb)] at hsq
    exact hcb.trans_le ((le_div_iff₀ hn).mpr (by simpa only [mul_comm b] using hsq))
  · intro c hc
    change s<c at hc
    let ε:=(c-s)/2
    have hε : 0<ε := by dsimp [ε];linarith
    filter_upwards [hL.eventually_gt_atTop 0,upper_radius_eventually d L hτ hL hv hG F J hJ hs hε] with n hn hhigh
    have hr:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hhigh
    rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hr
    have hsq:=(sq_le_sq₀ ENNReal.toReal_nonneg (sqrt_nonneg _)).mpr hr
    rw [sq_sqrt (mul_nonneg hn.le (add_nonneg hs0 hε.le))] at hsq
    have hh : (faceRadius G F J (d n) (L n)).toReal^2/L n≤s+ε :=
      (div_le_iff₀ hn).mpr (by simpa only [mul_comm (s+ε)] using hsq)
    exact hh.trans_lt (by dsimp only [ε];linarith)

def originalRadius (G : Full ι) (N : ℝ) (F : Finset (Finset ι)) (J : Finset ι) (d : ℕ) (L : ℝ) :=
  Experiment.radius (original (σ := Fin d) (N⁻¹•G)) Prod.fst (coverage F) (nominal J) (SingleLower.ee (-L))

theorem original_radius_limit (d : ℕ→ℕ) (L N : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (J : Finset ι) (hJ : ∃ A∈F,A⊆J)
    {cut : ℝ} (hs : ∀j,safeCut τ (diffCov G (some j) (some j)) cut) :
    Tendsto (fun n=>N n*(originalRadius G (N n) F J (d n) (L n)).toReal^2/L n)
      atTop (𝓝 (sharp (diffCov G) F J τ cut)) := by
  have hD : (diffCov G).PosDef:=congruence_posDef hG (delta_injective (ι := ι))
  apply (radius_limit d L hτ hL hv hD F J hJ hs).congr
  intro n
  unfold originalRadius faceRadius
  rw [original_radius_precision hG.posSemidef (hN n),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sqrt_nonneg _),mul_pow,sq_sqrt (inv_nonneg.mpr (hN n).le),
    mul_inv_cancel_left₀ (hN n).ne']

theorem cutoff_independent (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (J : Finset ι) (hJ : ∃ A∈F,A⊆J)
    {a b : ℝ} (ha : ∀j,safeCut τ (G (some j) (some j)) a) (hb : ∀j,safeCut τ (G (some j) (some j)) b) :
    sharp G F J τ a=sharp G F J τ b :=
  tendsto_nhds_unique (radius_limit d L hτ hL hv hG F J hJ ha) (radius_limit d L hτ hL hv hG F J hJ hb)

end
end ConfidenceBalls.MultiFace
