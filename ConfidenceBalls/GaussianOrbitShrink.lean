module

public import ConfidenceBalls.GaussianOrbitProgram

/-! The finite-dimensional calibration changes the true nominal Gram
from B to pB. Monotonicity then gives a bound in terms of B itself,
with no restriction on its size, rank or eigenspaces. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

omit [DecidableEq ι] [DecidableEq η] [Fintype ι] in
theorem scaled_factor_gram (X : Matrix η ι ℝ) {p : ℝ} (hp : 0≤p) :
    Studies.diagGram (√p•X)=p•Studies.diagGram X := by
  change (√p•X)ᵀ*(√p•X)=p•(Xᵀ*X)
  simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,sq_sqrt hp]

omit [DecidableEq ι] [DecidableEq η] in
theorem scaled_displacement (Y M : Matrix η ι ℝ) {p : ℝ} (hp : 0≤p) :
    Orbit.squaredDifference (√p•Y) (√p•M)=p*Orbit.squaredDifference Y M := by
  simp only [Orbit.squaredDifference,Matrix.smul_apply,smul_eq_mul,← mul_sub,mul_pow,sq_sqrt hp,Finset.mul_sum]

theorem diagnostic_shrink {τ v p Q : ℝ} (hτ : 0<τ) (hv : 0<v) (hp : 0<p) (hvt : p*v≤τ) (hpQ : p*Q≤1)
    {H B : Matrix ι ι ℝ} (h : diagnosticAccept v Q H B) :
    diagnosticAccept τ 1 (proxy 1 τ v p H) (p•B) := by
  obtain ⟨T,Y,M,hT,hY,hM,hc⟩:=h
  have ht : (proxy 1 τ v p T).PosDef :=
    (hT.smul hp).add_posSemidef (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hvt))
  refine ⟨proxy 1 τ v p T,√p•Y,√p•M,ht,?_,?_,?_⟩
  · rw [scaled_factor_gram _ hp.le,← hY]
    simp only [proxy,smul_add];abel
  · rw [scaled_factor_gram _ hp.le,hM]
  · have hh:=cost_transfer Matrix.PosDef.one hT hv hτ hp hvt
    change wishartCost τ 1 (proxy 1 τ v p T)≤p*wishartCost v 1 T at hh
    rw [scaled_displacement _ _ hp.le]
    nlinarith [mul_le_mul_of_nonneg_left hc hp.le]

theorem fiber_width_at_gram {G : Full ι} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ)
    {H B : Matrix ι ι ℝ} (hd : diagnosticAccept τ 1 H B) (hn : (configurationFiber G τ H).Nonempty) :
    max 0 (sSup (Fiber.value H '' configurationFiber G τ H))≤configurationValue G τ B := by
  refine max_le (configuration_nonneg hG hτ B) (csSup_le (hn.image _) ?_)
  rintro z ⟨P,⟨S,hs,he,rfl⟩,rfl⟩
  apply le_csSup ⟨_,configuration_bounded hG hτ B⟩
  exact mem_insert_of_mem _ ⟨S,hs,he.symm ▸ hd,he ▸ rfl⟩

theorem shrink_width {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1)
    {τ v p Q : ℝ} (hτ : 0<τ) (hv : 0<v) (hp : 0<p) (hp1 : p≤1) (hvt : p*v≤τ) (hQ : p*Q≤1)
    {S : Full ι} (hj : jointAccept (anchorOnly ι) G v Q S) {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    (hd : diagnosticAccept v Q (diag S) B) :
    let V:=proxy G τ v p S
    pt V∈configurationFiber G τ (diag V) ∧
      max 0 (sSup (Fiber.value (diag V) '' configurationFiber G τ (diag V)))≤configurationValue G τ B := by
  let V:=proxy G τ v p S
  have hm : pt V∈configurationFiber G τ (diag V) := ⟨V,joint_transfer hG _ hv hτ hp hvt hQ hj,rfl,rfl⟩
  have he : diag V=proxy 1 τ v p (diag S) := by
    change proxy (diag G) τ v p (diag S)=_;rw [hwhite]
  have hD : diagnosticAccept τ 1 (diag V) (p•B) := he ▸ diagnostic_shrink hτ hv hp hvt hQ hd
  have hi : (B-p•B).PosSemidef := by
    rw [show B-p•B=(1-p)•B by rw [sub_smul,one_smul]]
    exact hB.smul (sub_nonneg.mpr hp1)
  exact ⟨hm,(fiber_width_at_gram hG hτ hD ⟨_,hm⟩).trans (configuration_mono hG hτ hi)⟩

end
end ConfidenceBalls.MultiFace
