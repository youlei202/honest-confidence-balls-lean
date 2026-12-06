module

public import ConfidenceBalls.RawFourier
public import Mathlib.Probability.Moments.Variance

/-! Quantitative projection estimates for genuinely bounded rows.
Clipping and centering produce such rows under polynomial moment bounds. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a bounded tilt the density of the tilted law lies between two
constants whose ratio tends to one as the tilt vanishes. -/
theorem bounded_weights (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Measurable f) {k : ℝ} (hb : ∀ᵐ x ∂P, |f x|≤k) :
    Integrable (fun x => exp (f x)) P ∧
    ∀ᵐ x ∂P, exp (-2*k)≤exp (f x)/(∫ y, exp (f y) ∂P) ∧
      exp (f x)/(∫ y, exp (f y) ∂P)≤exp (2*k) := by
  let M := ∫ y, exp (f y) ∂P
  have he : Integrable (fun x => exp (f x)) P := by
    apply Integrable.mono' (integrable_const (exp k)) (by fun_prop)
    filter_upwards [hb] with x hx
    simpa only [Real.norm_eq_abs,abs_of_pos (exp_pos _)] using exp_le_exp.mpr (abs_le.mp hx).2
  have hlo : exp (-k) ≤ M := by
    have hh := integral_mono_ae (integrable_const (exp (-k))) he
      (hb.mono fun _ hx => exp_le_exp.mpr (abs_le.mp hx).1)
    simpa only [integral_const,probReal_univ,one_smul] using hh
  have hhi : M ≤ exp k := by
    have hh := integral_mono_ae he (integrable_const (exp k))
      (hb.mono fun _ hx => exp_le_exp.mpr (abs_le.mp hx).2)
    simpa only [integral_const,probReal_univ,one_smul] using hh
  have hp := (exp_pos (-k)).trans_le hlo
  refine ⟨he,?_⟩
  filter_upwards [hb] with x hx
  change exp (-2*k)≤exp (f x)/M ∧ exp (f x)/M≤exp (2*k)
  constructor
  · rw [le_div_iff₀ hp]
    calc
      _ ≤ exp (-2*k)*exp k := mul_le_mul_of_nonneg_left hhi (exp_nonneg _)
      _ ≤ _ := by rw [← exp_add];apply exp_le_exp.mpr; linarith [(abs_le.mp hx).1]
  · rw [div_le_iff₀ hp]
    calc
      _ ≤ exp (2*k)*exp (-k) := by rw [← exp_add];apply exp_le_exp.mpr;linarith [(abs_le.mp hx).2]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (exp_nonneg _)

/-- Comparison of nonnegative expectations before and after bounded
tilting. The test only needs a finite first moment under the original law. -/
theorem bounded_tilt_expect (P : Measure Ω) [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : Measurable f) {k : ℝ} (hb : ∀ᵐ x ∂P, |f x|≤k)
    (hg : Integrable g P) (hgn : ∀ᵐ x ∂P, 0≤g x) :
    exp (-2*k)*(∫ x, g x ∂P) ≤ (∫ x, g x ∂P.tilted f) ∧
      (∫ x, g x ∂P.tilted f) ≤ exp (2*k)*(∫ x, g x ∂P) := by
  let w x := exp (f x)/(∫ y, exp (f y) ∂P)
  obtain ⟨hI,hW⟩ := bounded_weights P hf hb
  have hw : Integrable (fun x => w x*g x) P := by
    apply Integrable.mono' (hg.const_mul (exp (2*k))) (by dsimp [w];fun_prop)
    filter_upwards [hW,hgn] with x hx h'
    have hpos : 0≤w x*g x := mul_nonneg (by dsimp [w]; positivity [integral_exp_pos hI]) h'
    rw [Real.norm_eq_abs,abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right hx.2 h'
  rw [integral_tilted,← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono_ae (hg.const_mul _) hw ((hW.and hgn).mono fun _ h => mul_le_mul_of_nonneg_right h.1.1 h.2),
    integral_mono_ae hw (hg.const_mul _) ((hW.and hgn).mono fun _ h => mul_le_mul_of_nonneg_right h.1.2 h.2)⟩

private theorem exp_quadratic {y k : ℝ} (hy : |y|≤k) (hk : k≤1) :
    exp y≤1+y+(1/2+k)*y^2 := by
  have h := Real.exp_bound (x := y) (hy.trans hk) (n := 3) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hu := (abs_le.mp h).2
  have h₃ : |y|^3≤k*y^2 := by
    rw [pow_succ,sq_abs,mul_comm (y^2)]
    exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)
  nlinarith only [hu,h₃,pow_nonneg (abs_nonneg y) 3]

/-- The row Laplace transform for a bounded centered tilt has the leading
coefficient one half, uniformly as the bound on the tilt tends to zero. -/
theorem bounded_mgf (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    {k : ℝ} (hb : ∀ᵐ x ∂P, |f x|≤k) (hk : k≤1) (hm : ∫ x, f x ∂P=0) :
    (∫ x, exp (f x) ∂P)≤exp ((1/2+k)*∫ x, (f x)^2 ∂P) := by
  have hmem : MemLp f 2 P := MemLp.of_bound hf.aestronglyMeasurable k (by simpa only [Real.norm_eq_abs] using hb)
  have h₁ := hmem.integrable (by norm_num)
  have h₂ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hmem
  have hI := (bounded_weights P hf hb).1
  have hcomp := integral_mono_ae hI (((integrable_const (1:ℝ)).add h₁).add (h₂.const_mul (1/2+k)))
    (hb.mono fun _ hx => exp_quadratic hx hk)
  change (∫ x, exp (f x) ∂P) ≤ (∫ x, (1+f x)+(1/2+k)*(f x)^2 ∂P) at hcomp
  rw [integral_add (f := fun x => 1+f x) (g := fun x => (1/2+k)*(f x)^2) ((integrable_const (1:ℝ)).add h₁) (h₂.const_mul _),
    integral_add (f := fun _ => (1:ℝ)) (integrable_const _) h₁,integral_const,probReal_univ,one_smul,hm,add_zero,integral_const_mul] at hcomp
  exact hcomp.trans (by linarith [Real.add_one_le_exp ((1/2+k)*∫ x, (f x)^2 ∂P)])

end
end ConfidenceBalls.Raw
