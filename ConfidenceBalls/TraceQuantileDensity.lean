module

public import ConfidenceBalls.TraceQuantileTilt

/-! The diagonal exponential tilt as an equality of probability measures.
The tilted law is an affine transform of unit-variance Gaussian variables,
with a possibly different scale and displacement in every coordinate. -/

@[expose] public section

namespace ConfidenceBalls.TraceQuantile

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

def diagLaw (m : ι → ℝ) (v : ι → ℝ≥0) : Measure (ι → ℝ) := Measure.pi (fun i => gaussianReal (m i) (v i))
def diagDensity (m : ι → ℝ) (v : ι → ℝ≥0) (x : ι → ℝ) := ∏ i, gaussianPDFReal (m i) (v i) (x i)

instance (m : ι → ℝ) (v : ι → ℝ≥0) : IsProbabilityMeasure (diagLaw m v) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

@[fun_prop] theorem measurable_diagDensity (m : ι → ℝ) (v : ι → ℝ≥0) :
    Measurable (diagDensity m v) := by unfold diagDensity; fun_prop

theorem diag_density (m : ι → ℝ) {v : ι → ℝ≥0} (hv : ∀ i, v i ≠ 0) :
    (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (diagDensity m v x)) = diagLaw m v := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [MeasureTheory.withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, ENNReal.ofReal (diagDensity m v x) ∂(Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict
    (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  have hi : Integrable (diagDensity m v) (Measure.pi (fun i => (volume : Measure ℝ).restrict (s i))) :=
    Integrable.fintype_prod fun i => (integrable_gaussianPDFReal (m i) (v i)).restrict
  have hn (x : ι → ℝ) : 0 ≤ diagDensity m v x := Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  unfold diagDensity
  rw [integral_fintype_prod_eq_prod]
  simp_rw [gaussianReal_apply_eq_integral _ (hv _)]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

@[fun_prop] theorem measurable_squared (a : ι → ℝ) : Measurable (Spectral.squared a) := by
  unfold Spectral.squared
  fun_prop

def tiltingMean (a m : ι → ℝ) (h : ℝ) (i : ι) := factor a h i*m i
def standardMean (a m : ι → ℝ) (h : ℝ) (i : ι) := √(factor a h i)*m i
def weight (a : ι → ℝ) (h : ℝ) (i : ι) := (factor a h i-1)/2
def liftSample (a : ι → ℝ) (h : ℝ) (z : ι → ℝ) (i : ι) := √(factor a h i)*z i

omit [Fintype ι] in
theorem weight_identity (a : ι → ℝ) {h : ℝ} (hd : ∀ i, 0 < 1-2*h*a i) (i : ι) :
    weight a h i=h*a i*factor a h i := by
  dsimp [weight,factor]
  field_simp [(hd i).ne']
  ring

theorem gaussian_tilt (a m : ι → ℝ) {h : ℝ} (hd : ∀ i, 0 < 1-2*h*a i) :
    (GaussianNorm.law m).withDensity (fun x => ENNReal.ofReal (exp (h*Spectral.squared a x - Spectral.logMoment a m h))) =
    (GaussianNorm.law (standardMean a m h)).map (liftSample a h) := by
  let v (i : ι) : ℝ≥0 := ⟨factor a h i,(factor_pos hd i).le⟩
  have hv (i : ι) : 0 < v i := by exact_mod_cast factor_pos hd i
  have hpush : MeasurePreserving (liftSample a h) (GaussianNorm.law (standardMean a m h))
      (diagLaw (tiltingMean a m h) v) := by
    refine measurePreserving_pi _ _ (f := fun i x => √(factor a h i)*x) ?_
    intro i
    refine ⟨by fun_prop,?_⟩
    rw [gaussianReal_map_const_mul]
    congr 1
    · change √(factor a h i)*(√(factor a h i)*m i)=factor a h i*m i
      rw [← mul_assoc,Real.mul_self_sqrt (factor_pos hd i).le]
    · ext
      simp [v,Real.sq_sqrt (factor_pos hd i).le]
      rfl
  rw [hpush.map_eq,← diag_density _ (fun i => (hv i).ne')]
  have hP : (GaussianNorm.law m) =
      volume.withDensity (fun x => ENNReal.ofReal (diagDensity m (fun _ => 1) x)) :=
    (diag_density m (fun _ => one_ne_zero)).symm
  rw [hP,← withDensity_mul]
  rotate_left
  · fun_prop
  · fun_prop
  congr 1
  funext x
  have hratio (i : ι) : gaussianPDFReal (m i) 1 (x i) *
      exp ((h*a i)*(x i)^2-(-log (1-2*h*a i)/2+(1/(1-2*h*a i)-1)*(m i)^2/2)) =
      gaussianPDFReal (tiltingMean a m h i) (v i) (x i) := by
    have hh : Radial.optimalTilt (v i)=h*a i := by
      change (1-((1-2*h*a i)⁻¹)⁻¹)/2=_
      rw [inv_inv]; ring
    have H := GaussianNorm.tilted_density (m i) (x i) (hv i)
    rw [hh] at H
    change _ = exp (log ((1-2*h*a i)⁻¹)/2+((1-2*h*a i)⁻¹-1)*(m i)^2/2)*_ at H
    rw [log_inv] at H
    rw [exp_sub,← mul_div_assoc,div_eq_iff (exp_ne_zero _)]
    simpa [one_div,mul_comm (gaussianPDFReal _ _ _),tiltingMean,
      show (v i:ℝ)=factor a h i from rfl] using H
  have hr : diagDensity m (fun _ => 1) x * exp (h*Spectral.squared a x-Spectral.logMoment a m h) =
      diagDensity (tiltingMean a m h) v x := by
    unfold diagDensity Spectral.squared Spectral.logMoment
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,exp_sum,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simpa [mul_assoc] using hratio i
  have hn : 0 ≤ diagDensity m (fun _ => 1) x := Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
  rw [← hr,ENNReal.ofReal_mul hn]
  rfl

/-- The centered quadratic form in the new unit-variance coordinates. -/
theorem centered_statistic (a m : ι → ℝ) {h : ℝ} (hd : ∀ i, 0 < 1-2*h*a i) (z : ι → ℝ) :
    h*(Spectral.squared a (liftSample a h z)-center a m h) =
      ∑ i, weight a h i*((z i)^2-(1+(standardMean a m h i)^2)) := by
  unfold Spectral.squared center
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [weight_identity a hd i]
  dsimp [liftSample,standardMean,Radial.radiusAt]
  rw [mul_pow,mul_pow,sq_sqrt (factor_pos hd i).le]
  ring

end
end ConfidenceBalls.TraceQuantile
