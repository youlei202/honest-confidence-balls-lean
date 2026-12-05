module

public import ConfidenceBalls.LowerReconstruction
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Exact Gaussian testing for a shift in a single coordinate

The other coordinates can follow any common independent distribution. The
bound applies to every measurable event, with equality at the half-space.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory RealInnerProductSpace

namespace ConfidenceBalls.LowerBounds

/-- Standard normal lower-tail probability, in the same type as an event measure. -/
noncomputable def standardNormalCDF (q : ℝ) : ℝ≥0∞ := gaussianReal 0 1 (Iic q)

private noncomputable def shiftRatio (t x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (t ^ 2 / 2 - t * x))

private theorem gaussian_ratio (t x : ℝ) :
    gaussianPDF 0 1 x = shiftRatio t x * gaussianPDF t 1 x := by
  simp only [gaussianPDF, shiftRatio, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 1
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private theorem shiftRatio_antitone {t : ℝ} (ht : 0 ≤ t) : Antitone (shiftRatio t) := by
  intro x y hxy
  apply ENNReal.ofReal_le_ofReal
  exact Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy ht) _)

theorem gaussian_shift_cut_mass (q t : ℝ) :
    gaussianReal t 1 (Iic (q + t)) = standardNormalCDF q := by
  have hmap := gaussianReal_map_add_const (μ := 0) (v := 1) t
  rw [zero_add] at hmap
  rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_Iic, standardNormalCDF]
  congr 1
  ext x
  change (x + t ≤ q + t) ↔ x ≤ q
  constructor <;> intro h <;> linarith

/-- If an event has probability at most `Φ(q)` under a shift of distance
`t ≥ 0`, its probability under the reference is at most `Φ(q+t)`. Coordinates
orthogonal to the displacement, and any independent random seed, can be
included in `ancillary`. The bound charges the unconditional state error. -/
theorem gaussian_shift_kernel {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    (ancillary : Measure A) [IsProbabilityMeasure ancillary] (κ : Kernel (A × ℝ) Y)
    [IsMarkovKernel κ] (q t : ℝ) (ht : 0 ≤ t) :
    Transfer.SmallEventBound (κ ∘ₘ ancillary.prod (gaussianReal t 1))
      (κ ∘ₘ ancillary.prod (gaussianReal 0 1)) univ
      (standardNormalCDF q) (standardNormalCDF (q + t)) := by
  let base := ancillary.prod (volume : Measure ℝ)
  let pdf (m : ℝ) (z : A × ℝ) := gaussianPDF m 1 z.2
  let cut : Set (A × ℝ) := univ ×ˢ Iic (q + t)
  have hcut : MeasurableSet cut := MeasurableSet.univ.prod measurableSet_Iic
  have hdensity (m : ℝ) : ancillary.prod (gaussianReal m 1) = base.withDensity (pdf m) := by
    rw [gaussianReal_of_var_ne_zero m one_ne_zero, prod_withDensity_right (measurable_gaussianPDF _ _)]
  have : IsFiniteMeasure (base.withDensity (pdf t)) := by
    rw [← hdensity]
    infer_instance
  have hstatecut : base.withDensity (pdf t) cut = standardNormalCDF q := by
    rw [← hdensity, Measure.prod_prod, measure_univ, one_mul, gaussian_shift_cut_mass]
  have hrefcut : base.withDensity (pdf 0) cut = standardNormalCDF (q + t) := by
    rw [← hdensity, Measure.prod_prod, measure_univ, one_mul]
    rfl
  intro E hE hsmall
  rw [univ_inter, hdensity, ← hrefcut]
  apply Transfer.likelihood_cut_kernel (f := pdf 0) (g := pdf t)
    base ((measurable_gaussianPDF 0 1).comp measurable_snd)
      ((measurable_gaussianPDF t 1).comp measurable_snd) κ
    hcut hE (shiftRatio t (q + t))
  · intro z hz
    change _ ≤ gaussianPDF 0 1 z.2
    rw [gaussian_ratio t]
    exact mul_le_mul_left (shiftRatio_antitone ht hz.2) _
  · intro z hz
    change gaussianPDF 0 1 z.2 ≤ _
    rw [gaussian_ratio t]
    have hlt : q + t < z.2 := lt_of_not_ge (fun hx ↦ hz ⟨mem_univ _, hx⟩)
    exact mul_le_mul_left (shiftRatio_antitone ht hlt.le) _
  · rw [hstatecut, ← hdensity]
    exact hsmall

/-- Direct observation is the identity-kernel case. -/
theorem gaussian_shift_small_event {A : Type*} [MeasurableSpace A]
    (ancillary : Measure A) [IsProbabilityMeasure ancillary] (q t : ℝ) (ht : 0 ≤ t) :
    Transfer.SmallEventBound (ancillary.prod (gaussianReal t 1))
      (ancillary.prod (gaussianReal 0 1)) univ
      (standardNormalCDF q) (standardNormalCDF (q + t)) := by
  simpa only [Measure.id_comp] using gaussian_shift_kernel ancillary Kernel.id q t ht

/-- A measurable observation map gives the same bound after a rotation,
affine embedding or further loss of information. -/
theorem gaussian_shift_mapped {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    (ancillary : Measure A) [IsProbabilityMeasure ancillary]
    (observe : A × ℝ → Y) (hm : Measurable observe) (q t : ℝ) (ht : 0 ≤ t) :
    Transfer.SmallEventBound ((ancillary.prod (gaussianReal t 1)).map observe)
      ((ancillary.prod (gaussianReal 0 1)).map observe) univ
      (standardNormalCDF q) (standardNormalCDF (q + t)) := by
  apply Transfer.smallEventBound_map _ _ hm MeasurableSet.univ
  simpa only [preimage_univ] using gaussian_shift_small_event ancillary q t ht

section GaussianVector

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- In the direction of a unit vector the shifted standard Gaussian has a
one-dimensional shifted normal law, independently of its orthogonal residual.
The displayed common observation map works at every scalar location. -/
theorem gaussian_axis_representation (u : V) (hu : ‖u‖ = 1) (t : ℝ) :
    (((stdGaussian V).map (ℝ ∙ u)ᗮ.starProjection).prod (gaussianReal t 1)).map
      (fun z : V × ℝ ↦ z.2 • u + z.1) = (stdGaussian V).map (t • u + ·) := by
  let S : Submodule ℝ V := ℝ ∙ u
  let residual := (stdGaussian V).map Sᗮ.starProjection
  have hstd : (stdGaussian V).map (innerSL ℝ u) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [innerSL_apply_norm, hu]
  have hscalar : ((stdGaussian V).map (t • u + ·)).map (innerSL ℝ u) = gaussianReal t 1 := by
    calc
      _ = ((stdGaussian V).map (innerSL ℝ u)).map (· + t) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1
        funext x
        change ⟪u, t • u + x⟫ = ⟪u, x⟫ + t
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
        ring
      _ = _ := by rw [hstd, gaussianReal_map_add_const, zero_add]
  have haxis : ((stdGaussian V).map (t • u + ·)).map S.starProjection =
      (gaussianReal t 1).map (fun z : ℝ ↦ z • u) := by
    rw [← hscalar, Measure.map_map
      (μ := (stdGaussian V).map (t • u + ·))
      (show Measurable (fun z : ℝ ↦ z • u) by fun_prop)
      ((innerSL ℝ u).continuous.measurable)]
    apply congrArg (fun f : V → V ↦ ((stdGaussian V).map (t • u + ·)).map f)
    exact funext fun x ↦ Submodule.starProjection_unit_singleton ℝ hu x
  have hrestore := Transfer.restoreProjection_exact S (t • u)
    (S.smul_mem t (Submodule.subset_span (by simp)))
  rw [Transfer.restoreProjection, ← Measure.comp_assoc, Measure.deterministic_comp_eq_map,
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const, haxis] at hrestore
  have hprod : ((gaussianReal t 1).map (fun z : ℝ ↦ z • u)).prod residual =
      (residual.prod (gaussianReal t 1)).map (fun z : V × ℝ ↦ (z.2 • u, z.1)) := by
    calc
      _ = ((gaussianReal t 1).prod residual).map (Prod.map (fun z : ℝ ↦ z • u) id) := by
        simpa only [Measure.map_id] using Measure.map_prod_map (gaussianReal t 1) residual
          (show Measurable (fun z : ℝ ↦ z • u) by fun_prop) measurable_id
      _ = _ := by
        rw [← Measure.prod_swap (μ := residual) (ν := gaussianReal t 1),
          Measure.map_map (by fun_prop) measurable_swap]
        rfl
  change (((gaussianReal t 1).map (fun z : ℝ ↦ z • u)).prod residual).map _ = _ at hrestore
  rw [hprod, Measure.map_map (by fun_prop) (by fun_prop)] at hrestore
  exact hrestore

/-- The exact Gaussian small-event bound in any finite dimension. The norm
of the shift is the sole parameter, including a zero shift in dimension zero. -/
theorem gaussian_vector_kernel {Y : Type*} [MeasurableSpace Y] (κ : Kernel V Y)
    [IsMarkovKernel κ] (a : V) (q : ℝ) :
    Transfer.SmallEventBound (κ ∘ₘ (stdGaussian V).map (a + ·)) (κ ∘ₘ stdGaussian V) univ
      (standardNormalCDF q) (standardNormalCDF (q + ‖a‖)) := by
  by_cases ha : a = 0
  · subst a
    simp [Transfer.SmallEventBound]
  let u := ‖a‖⁻¹ • a
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn]
  have hau : ‖a‖ • u = a := by simp [u, smul_smul, hn]
  let ob (z : V × ℝ) := z.2 • u + z.1
  have hob : Measurable ob := by dsimp [ob]; fun_prop
  have h := gaussian_shift_kernel ((stdGaussian V).map (ℝ ∙ u)ᗮ.starProjection)
    (κ ∘ₖ Kernel.deterministic ob hob) q ‖a‖ (norm_nonneg _)
  simp only [← Measure.comp_assoc, Measure.deterministic_comp_eq_map, ob,
    gaussian_axis_representation u hu, hau] at h
  simpa using h

/-- In the direct Gaussian experiment the shifted normal-CDF bound is exact. -/
theorem gaussian_vector_small_event (a : V) (q : ℝ) :
    Transfer.SmallEventBound ((stdGaussian V).map (a + ·)) (stdGaussian V) univ
      (standardNormalCDF q) (standardNormalCDF (q + ‖a‖)) := by
  simpa only [Measure.id_comp] using gaussian_vector_kernel Kernel.id a q

end GaussianVector

end ConfidenceBalls.LowerBounds
