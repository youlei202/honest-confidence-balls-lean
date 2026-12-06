module

public import ConfidenceBalls.GaussianNorm
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Exact likelihood-ratio moments for two product Gaussian laws. The
resulting test bound applies to every measurable randomized event. -/

@[expose] public section

namespace ConfidenceBalls.GaussianPower

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι]

def law (m : ι → ℝ) (v : ℝ≥0) : Measure (ι → ℝ) := Measure.pi (fun i => gaussianReal (m i) v)

instance (m : ι → ℝ) (v : ℝ≥0) : IsProbabilityMeasure (law m v) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => gaussianReal (m i) v)))

def density (m : ι → ℝ) (v : ℝ≥0) (x : ι → ℝ) : ℝ := ∏ i, gaussianPDFReal (m i) v (x i)

theorem density_nonneg (m : ι → ℝ) (v : ℝ≥0) (x : ι → ℝ) : 0 ≤ density m v x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem withDensity_eq (m : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (density m v x)) = law m v := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [MeasureTheory.withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, ENNReal.ofReal (density m v x) ∂(Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict
    (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  have hi : Integrable (density m v) (Measure.pi (fun i => (volume : Measure ℝ).restrict (s i))) :=
    Integrable.fintype_prod fun i => (integrable_gaussianPDFReal (m i) v).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (density_nonneg _ _))]
  unfold density
  rw [integral_fintype_prod_eq_prod]
  simp_rw [gaussianReal_apply_eq_integral _ hv]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

def score (m v x : ℝ) := -log v/2 + x^2/2-(x-m)^2/(2*v)

def logMoment (v s d b : ℝ) :=
  -s*d*log v/2-d*log (1-s*(v-1))/2+s*(1+s)*b/(2*(1-s*(v-1)))

private theorem pdf_log (m x : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    gaussianPDFReal m v x = exp (-(log (2*π)+log v)/2-(x-m)^2/(2*v)) := by
  have hp : (0:ℝ) < v := by exact_mod_cast hv
  have hs : 0 < 2*π*(v:ℝ) := by positivity
  rw [gaussianPDFReal_def,sub_eq_add_neg,exp_add]
  rw [← log_mul (show 2*π≠0 by positivity) hp.ne',neg_div,← log_sqrt hs.le,
    exp_neg,exp_log (sqrt_pos.mpr hs)]
  simp [neg_div]

theorem density_ratio (m x : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    gaussianPDFReal m v x = exp (score m v x)*gaussianPDFReal 0 1 x := by
  rw [pdf_log _ _ hv,pdf_log _ _ zero_lt_one,← exp_add]
  congr 1
  simp [score]
  ring

private theorem tilted_pdf (m x s : ℝ) {v : ℝ≥0} (hv : 0 < v)
    (hh : 0 < 1-s*((v:ℝ)-1)) :
    let h := 1-s*((v:ℝ)-1)
    let w : ℝ≥0 := ⟨(v:ℝ)/h,div_nonneg v.2 hh.le⟩
    exp (s*score m v x)*gaussianPDFReal m v x =
      exp (logMoment v s 1 (m^2))*gaussianPDFReal ((1+s)*m/h) w x := by
  dsimp only
  let h := 1-s*((v:ℝ)-1)
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  let w : ℝ≥0 := ⟨(v:ℝ)/h,div_nonneg v.2 hh.le⟩
  have hw : 0 < w := by exact_mod_cast (div_pos hv' hh : 0 < (v:ℝ)/h)
  rw [pdf_log m x hv, pdf_log ((1+s)*m/h) x hw, ← exp_add, ← exp_add]
  congr 1
  change _ = _ + (-(log (2*π)+log ((v:ℝ)/h))/2-(x-(1+s)*m/h)^2/(2*((v:ℝ)/h)))
  rw [log_div hv'.ne' hh.ne']
  unfold score logMoment
  dsimp [h]
  field_simp [hv'.ne',hh.ne']
  ring

theorem scalar_moment (m s : ℝ) {v : ℝ≥0} (hv : 0 < v) (hh : 0 < 1-s*((v:ℝ)-1)) :
    ∫ x, exp (s*score m v x) ∂gaussianReal m v = exp (logMoment v s 1 (m^2)) := by
  rw [integral_gaussianReal_eq_integral_smul hv.ne']
  simp_rw [smul_eq_mul, mul_comm (gaussianPDFReal m v _) (exp _), tilted_pdf m _ s hv hh]
  let h := 1-s*((v:ℝ)-1)
  let w : ℝ≥0 := ⟨(v:ℝ)/h,div_nonneg v.2 hh.le⟩
  have hw : w ≠ 0 := (show 0 < w from
    (show (0:ℝ) < (v:ℝ)/h from div_pos (by exact_mod_cast hv) hh)).ne'
  rw [integral_const_mul]
  change _ * (∫ x, gaussianPDFReal ((1+s)*m/h) w x) = _
  rw [integral_gaussianPDFReal_eq_one _ hw, mul_one]

def total (m : ι → ℝ) (v : ℝ≥0) (x : ι → ℝ) := ∑ i, score (m i) v (x i)

theorem product_ratio (m x : ι → ℝ) {v : ℝ≥0} (hv : 0 < v) :
    density m v x = exp (total m v x) * density 0 1 x := by
  unfold density total
  simp_rw [density_ratio _ _ hv]
  rw [Finset.prod_mul_distrib,exp_sum]
  rfl

theorem moment (m : ι → ℝ) (s : ℝ) {v : ℝ≥0} (hv : 0 < v) (hh : 0 < 1-s*((v:ℝ)-1)) :
    ∫ x, exp (s*total m v x) ∂law m v =
      exp (logMoment v s (Fintype.card ι) (GaussianNorm.normSq m)) := by
  unfold total law
  simp_rw [Finset.mul_sum,exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun i x => exp (s*score (m i) v x))]
  simp_rw [scalar_moment _ _ hv hh]
  rw [← exp_sum]
  congr 1
  unfold logMoment GaussianNorm.normSq
  simp_rw [div_eq_mul_inv,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum]
  ring

@[fun_prop] theorem measurable_density (m : ι → ℝ) (v : ℝ≥0) : Measurable (density m v) := by
  unfold density
  fun_prop

@[fun_prop] theorem measurable_total (m : ι → ℝ) (v : ℝ≥0) : Measurable (total m v) := by
  unfold total score
  fun_prop

private theorem tilted_law (m : ι → ℝ) {v : ℝ≥0} (hv : 0 < v) :
    (law 0 1).withDensity (fun x => ENNReal.ofReal (exp (total m v x))) = law m v := by
  rw [← withDensity_eq 0 one_ne_zero, ← withDensity_eq m hv.ne', ← withDensity_mul]
  · congr 1
    funext x
    simp [product_ratio m x hv, ENNReal.ofReal_mul (exp_pos _).le, mul_comm]
  all_goals fun_prop

theorem transfer (m : ι → ℝ) {v : ℝ≥0} (hv : 0 < v) {s : ℝ} (hs : 0 < s)
    (hh : 0 < 1-s*((v:ℝ)-1)) (z : ℝ) (f : (ι → ℝ) → ℝ≥0∞)
    (hf : Measurable f) (hf1 : ∀ x, f x ≤ 1) :
    ∫⁻ x, f x ∂law m v ≤ ENNReal.ofReal (exp z) * (∫⁻ x, f x ∂law 0 1) +
      ENNReal.ofReal (exp (logMoment v s (Fintype.card ι) (GaussianNorm.normSq m) - s*z)) := by
  let p := law (0 : ι → ℝ) 1
  let q := law m v
  let r := fun x => ENNReal.ofReal (exp (total m v x))
  let g := fun x => ENNReal.ofReal (exp (s*total m v x))
  have hr : Measurable r := by dsimp [r]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hq : p.withDensity r = q := tilted_law m hv
  have he := moment m s hv hh
  have hi : Integrable (fun x => exp (s*total m v x)) q := by
    by_contra hn
    rw [show (∫ x, exp (s*total m v x) ∂law m v) = 0 from integral_undef hn] at he
    exact (exp_pos _).ne he
  have hmg : (∫⁻ x, g x ∂q) = ENNReal.ofReal (exp (logMoment v s (Fintype.card ι)
      (GaussianNorm.normSq m))) := by
    rw [← he]
    exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)).symm
  let A := ENNReal.ofReal (exp z)
  let C := ENNReal.ofReal (exp (-s*z))
  have hc : ∀ x, r x * f x ≤ A * f x + C * (r x * g x) := by
    intro x
    by_cases hz : total m v x ≤ z
    · exact le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hz)) _)
    · have h1 : 1 ≤ C * g x := by
        dsimp [C,g]
        rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
        exact ENNReal.one_le_ofReal.mpr (one_le_exp (by nlinarith [lt_of_not_ge hz]))
      calc
        r x * f x ≤ r x * (C * g x) := mul_le_mul_right ((hf1 x).trans h1) _
        _ = C * (r x * g x) := by ac_rfl
        _ ≤ _ := le_add_left le_rfl
  change (∫⁻ x, f x ∂q) ≤ _
  rw [← hq,lintegral_withDensity_eq_lintegral_mul p hr hf]
  calc
    _ ≤ ∫⁻ x, A*f x + C*(r x*g x) ∂p := lintegral_mono hc
    _ = A * (∫⁻ x, f x ∂p) + C * (∫⁻ x, g x ∂q) := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ hf,
        lintegral_const_mul _ (show Measurable (fun x => r x*g x) from hr.mul hg),← hq,lintegral_withDensity_eq_lintegral_mul p hr hg]
      rfl
    _ = _ := by
      rw [hmg]
      dsimp [C,A,p]
      rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
      congr 3
      ring

end
end ConfidenceBalls.GaussianPower
