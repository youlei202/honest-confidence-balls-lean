module

public import ConfidenceBalls.LowerBounds
public import ConfidenceBalls.LowerReconstruction

@[expose] public section

/-!
# A finite-sample converse on a common diagnostic box

The observable coordinate is `H`, the remaining Gram coordinates are `Y`.
The common projected reporting law is a kernel from `H` to `W`. An
alternative may use its own conditional law on the full reporting actions
`Z`. Reflection acts on those actions at fixed Gram coordinates.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace ConfidenceBalls.LowerBounds

variable {H Y W Z ι : Type*}
  [MeasurableSpace H] [MeasurableSpace Y] [MeasurableSpace W] [MeasurableSpace Z]

/-- Multiply a nonnegative test function by a lower density bound on a box. -/
theorem integral_of_density_lower {X : Type*} [MeasurableSpace X] (base : Measure X)
    {box : Set X} (hbox : MeasurableSet box) {density test : X → ℝ≥0∞}
    (hdensity : Measurable density) (htest : Measurable test) (c : ℝ≥0∞)
    (hlower : ∀ᵐ x ∂base, x ∈ box → c ≤ density x) :
    c * (∫⁻ x in box, test x ∂base) ≤ ∫⁻ x, test x ∂base.withDensity density := by
  rw [← lintegral_const_mul c htest,
    lintegral_withDensity_eq_lintegral_mul₀ hdensity.aemeasurable htest.aemeasurable]
  exact (setLIntegral_mono_ae' hbox (hlower.mono fun x hx hxb ↦
    mul_le_mul_left (hx hxb) (test x))).trans (setLIntegral_le_lintegral _ _)

/-- A lower joint density on `A × B` converts a conditional reflection bound
into an actual alternative miss probability. The projected weight distribution
in `bad` depends only on the observable diagnostic. -/
theorem fiber_box_mass (μ : Measure H) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {A : Set H} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {density : H × Y → ℝ≥0∞} (hden : Measurable density) (c a : ℝ≥0∞)
    (hlower : ∀ᵐ z ∂μ.prod ν, z ∈ A ×ˢ B → a ≤ density z)
    (hvol : c ≤ a * ν B) (κ : Kernel H W) [IsMarkovKernel κ]
    (actions : Kernel (H × Y) Z) [IsSFiniteKernel actions]
    {bad : Set (H × W)} {miss : Set ((H × Y) × Z)}
    (hbad : MeasurableSet bad) (hmiss : MeasurableSet miss)
    (project : H × Y → Z → W) (reflect : H × Y → Z → Z)
    (hproj : ∀ z ∈ A ×ˢ B, Measurable (project z))
    (hcommon : ∀ z ∈ A ×ˢ B, (actions z).map (project z) = κ z.1)
    (hsym : ∀ z ∈ A ×ˢ B, MeasurePreserving (reflect z) (actions z) (actions z))
    (hpair : ∀ z ∈ A ×ˢ B, ∀ u, (z.1, project z u) ∈ bad →
      (z, u) ∈ miss ∨ (z, reflect z u) ∈ miss) :
    c * (∫⁻ h in A, κ h (Prod.mk h ⁻¹' bad) ∂μ) ≤
      2 * (((μ.prod ν).withDensity density) ⊗ₘ actions) miss := by
  let b (h : H) := κ h (Prod.mk h ⁻¹' bad)
  let m (z : H × Y) := actions z (Prod.mk z ⁻¹' miss)
  have hb : Measurable b := Kernel.measurable_kernel_prodMk_left hbad
  have hm : Measurable m := Kernel.measurable_kernel_prodMk_left hmiss
  have hcond (z : H × Y) (hz : z ∈ A ×ˢ B) : b z.1 ≤ 2 * m z := by
    change κ z.1 (Prod.mk z.1 ⁻¹' bad) ≤ _
    rw [← hcommon z hz, Measure.map_apply (hproj z hz) (measurable_prodMk_left hbad)]
    exact reflection_mass (actions z) (hsym z hz) (measurable_prodMk_left hmiss)
      (fun u hu ↦ hpair z hz u hu)
  have hprod : ∫⁻ z in A ×ˢ B, b z.1 ∂μ.prod ν = (∫⁻ h in A, b h ∂μ) * ν B := by
    rw [setLIntegral_prod (μ := μ) (ν := ν) (s := A) (t := B)
      (fun z : H × Y ↦ b z.1) (hb.comp measurable_fst).aemeasurable,
      ← lintegral_mul_const (ν B) hb]
    simp
  rw [Measure.compProd_apply hmiss]
  calc
    _ ≤ (a * ν B) * (∫⁻ h in A, b h ∂μ) := mul_le_mul_left hvol _
    _ = a * (∫⁻ z in A ×ˢ B, b z.1 ∂μ.prod ν) := by rw [hprod]; ac_rfl
    _ ≤ a * (∫⁻ z in A ×ˢ B, 2 * m z ∂μ.prod ν) :=
      mul_le_mul_right (setLIntegral_mono' (hA.prod hB) hcond) _
    _ = 2 * (a * (∫⁻ z in A ×ˢ B, m z ∂μ.prod ν)) := by
      rw [lintegral_const_mul _ hm]; ac_rfl
    _ ≤ _ := mul_le_mul_right (integral_of_density_lower _ (hA.prod hB) hden hm a hlower) _

/-- The finite list of alternatives may each have a different full action
kernel and box. A single projected reporting kernel must serve them all.
The density floor `c` incorporates each fiber-box volume. -/
theorem common_fiber_risk (μ : Measure H) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (I : Finset ι) {A : Set H} (hA : MeasurableSet A) (B : ι → Set Y)
    (hB : ∀ i ∈ I, MeasurableSet (B i)) (nominal : H → ℝ≥0∞)
    (joint : ι → H × Y → ℝ≥0∞) (hnom : Measurable nominal)
    (hjoint : ∀ i ∈ I, Measurable (joint i)) (c : ℝ≥0∞) (a : ι → ℝ≥0∞)
    (hden0 : ∀ᵐ h ∂μ, h ∈ A → c ≤ nominal h)
    (hden : ∀ i ∈ I, ∀ᵐ z ∂μ.prod ν, z ∈ A ×ˢ B i → a i ≤ joint i z)
    (hvol : ∀ i ∈ I, c ≤ a i * ν (B i))
    (κ : Kernel H W) [IsMarkovKernel κ] (actions : ι → Kernel (H × Y) Z)
    [∀ i, IsSFiniteKernel (actions i)] (wide : Set (H × W)) (bad : ι → Set (H × W))
    (miss : ι → Set ((H × Y) × Z)) (hwide : MeasurableSet wide)
    (hbad : ∀ i ∈ I, MeasurableSet (bad i)) (hmiss : ∀ i ∈ I, MeasurableSet (miss i))
    (hcover : ∀ h ∈ A, ∀ w, (h, w) ∈ wide ∨ ∃ i ∈ I, (h, w) ∈ bad i)
    (project : ι → H × Y → Z → W) (reflect : ι → H × Y → Z → Z)
    (hproj : ∀ i ∈ I, ∀ z ∈ A ×ˢ B i, Measurable (project i z))
    (hcommon : ∀ i ∈ I, ∀ z ∈ A ×ˢ B i, ((actions i) z).map (project i z) = κ z.1)
    (hsym : ∀ i ∈ I, ∀ z ∈ A ×ˢ B i,
      MeasurePreserving (reflect i z) (actions i z) (actions i z))
    (hpair : ∀ i ∈ I, ∀ z ∈ A ×ˢ B i, ∀ u, (z.1, project i z u) ∈ bad i →
      (z, u) ∈ miss i ∨ (z, reflect i z u) ∈ miss i) :
    c * μ A ≤ ((μ.withDensity nominal) ⊗ₘ κ) wide +
      ∑ i ∈ I, 2 * (((μ.prod ν).withDensity (joint i)) ⊗ₘ actions i) (miss i) := by
  classical
  let width (h : H) := κ h (Prod.mk h ⁻¹' wide)
  let fail (i : ι) (h : H) := κ h (Prod.mk h ⁻¹' bad i)
  have hwidth : Measurable width := Kernel.measurable_kernel_prodMk_left hwide
  have hfail (i : ι) (hi : i ∈ I) : Measurable (fail i) :=
    Kernel.measurable_kernel_prodMk_left (hbad i hi)
  have hc (h : H) (hh : h ∈ A) : (1 : ℝ≥0∞) ≤ width h + ∑ i ∈ I, fail i h := by
    have hsub : univ ⊆ (Prod.mk h ⁻¹' wide) ∪ ⋃ i ∈ I, Prod.mk h ⁻¹' bad i := by
      intro w _
      obtain hw | ⟨i, hi, hw⟩ := hcover h hh w
      · exact Or.inl hw
      · exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, hw⟩)
    simpa only [measure_univ] using
      ((measure_mono (μ := κ h) hsub).trans ((measure_union_le _ _).trans
        (add_le_add_right (measure_biUnion_finset_le I _) _)))
  calc
    c * μ A = c * (∫⁻ _ in A, (1 : ℝ≥0∞) ∂μ) := by simp
    _ ≤ c * (∫⁻ h in A, (width h + ∑ i ∈ I, fail i h) ∂μ) :=
      mul_le_mul_right (setLIntegral_mono' hA hc) _
    _ = c * (∫⁻ h in A, width h ∂μ) + ∑ i ∈ I, c * (∫⁻ h in A, fail i h ∂μ) := by
      rw [lintegral_add_left hwidth, lintegral_finsetSum I hfail, mul_add, Finset.mul_sum]
    _ ≤ _ := by
      apply add_le_add
      · rw [Measure.compProd_apply hwide]
        exact integral_of_density_lower μ hA hnom hwidth c hden0
      · apply Finset.sum_le_sum
        intro i hi
        exact fiber_box_mass μ ν hA (hB i hi) (hjoint i hi) c (a i) (hden i hi)
          (hvol i hi) κ (actions i) (hbad i hi) (hmiss i hi) (project i) (reflect i)
          (hproj i hi) (hcommon i hi) (hsym i hi) (hpair i hi)

/-- If every risk is at most `δ`, the box mass is at most `(1+2|I|)δ`.
Consequently any box with greater mass rules out that radius cap. -/
theorem fiber_risk_budget (I : Finset ι) {mass width δ : ℝ≥0∞} {miss : ι → ℝ≥0∞}
    (hbox : mass ≤ width + ∑ i ∈ I, 2 * miss i)
    (hnom : width ≤ δ) (halt : ∀ i ∈ I, miss i ≤ δ) :
    mass ≤ (1 + 2 * I.card) * δ := by
  calc
    mass ≤ δ + ∑ _i ∈ I, 2 * δ :=
      hbox.trans (add_le_add hnom (Finset.sum_le_sum fun i hi ↦ mul_le_mul_right (halt i hi) _))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- Every fixed positive box volume and exponent margin `η > 0` beats the
finite collection of errors, including the translation-averaging error. -/
theorem eventual_box_dominates {J : Type*} {l : Filter J} {L : J → ℝ}
    (hL : Filter.Tendsto L l Filter.atTop) {η volume : ℝ} (hη : 0 < η)
    (hvol : 0 < volume) (K : ℝ) :
    ∀ᶠ n in l, K * (Real.exp (-L n) + Real.exp (-(2 * L n))) <
      volume * Real.exp (-((1 - η) * L n)) := by
  have h₁ : Filter.Tendsto (fun n ↦ Real.exp (-η * L n)) l (nhds 0) :=
    Real.tendsto_exp_atBot.comp (hL.const_mul_atTop_of_neg (by linarith))
  have h₂ : Filter.Tendsto (fun n ↦ Real.exp (-(1 + η) * L n)) l (nhds 0) :=
    Real.tendsto_exp_atBot.comp (hL.const_mul_atTop_of_neg (by linarith))
  have hratio : Filter.Tendsto (fun n ↦ K * (Real.exp (-η * L n) +
      Real.exp (-(1 + η) * L n))) l (nhds 0) := by simpa using (h₁.add h₂).const_mul K
  filter_upwards [hratio.eventually (gt_mem_nhds hvol)] with n hn
  have h₃ : Real.exp (-L n) = Real.exp (-η * L n) * Real.exp (-((1 - η) * L n)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₄ : Real.exp (-(2 * L n)) =
      Real.exp (-(1 + η) * L n) * Real.exp (-((1 - η) * L n)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h₃, h₄, ← add_mul, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hn (Real.exp_pos _)

end ConfidenceBalls.LowerBounds
