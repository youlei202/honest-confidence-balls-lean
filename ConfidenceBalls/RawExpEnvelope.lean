module

public import ConfidenceBalls.RawBoundedDensity

/-! Dimension-free mixed moment bounds from two directional exponential
moment bounds. No independence of the two projections is required. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

/-- All moments below are properties of the marginal row law. -/
structure ExpMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) : Prop where
  measurable : Measurable f
  integrable : Integrable (fun x => exp |f x|) P
  bound : ∫ x, exp |f x| ∂P ≤ 2

def expMomentConstant (j : ℕ) : ℝ := 4*2^j*(j.factorial:ℝ)

private theorem power_exponential (x : ℝ) (hx : 0≤x) (j : ℕ) :
    exp (x/2)*x^j≤(2^j*(j.factorial:ℝ))*exp x := by
  have hf : (0:ℝ)<j.factorial := by positivity
  have hh := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (x/2) (by positivity : 0≤x/2) j)
  rw [div_pow] at hh
  have hg := (div_le_iff₀ (by positivity : 0<(2:ℝ)^j)).mp hh
  have he : exp (x/2)*exp (x/2)=exp x := by rw [← exp_add];congr 1;ring
  calc
    _ ≤ exp (x/2)*(exp (x/2)*(j.factorial:ℝ)*2^j) := mul_le_mul_of_nonneg_left hg (exp_nonneg _)
    _ = (2^j*(j.factorial:ℝ))*(exp (x/2)*exp (x/2)) := by ring
    _ = _ := by rw [he]

/-- Dominating the two normalized projections by their maximum allows
one to integrate mixed polynomial/exponential terms under dependence. -/
theorem mixed_envelope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g F : Ω → ℝ} (hf : ExpMoment P f) (hg : ExpMoment P g) (hF : Measurable F)
    (j : ℕ) {b : ℝ} (hb : 0≤b)
    (hdom : ∀ x, let M := max |f x| |g x|; |F x|≤b*(exp (M/2)*M^j)) :
    Integrable F P ∧ |∫ x, F x ∂P|≤b*expMomentConstant j := by
  let c : ℝ := 2^j*(j.factorial:ℝ)
  let D x := (b*c)*(exp |f x|+exp |g x|)
  have hc : 0≤c := by dsimp [c];positivity
  have hD : Integrable D P := (hf.integrable.add hg.integrable).const_mul _
  have H (x : Ω) : ‖F x‖≤D x := by
    let M := max |f x| |g x|
    have hm : 0≤M := (abs_nonneg _).trans (le_max_left _ _)
    have hsum : exp M ≤ exp |f x|+exp |g x| := by
      rcases le_total |f x| |g x| with hh|hh
      · rw [show M=|g x| from max_eq_right hh];linarith [exp_pos |f x|]
      · rw [show M=|f x| from max_eq_left hh];linarith [exp_pos |g x|]
    rw [Real.norm_eq_abs]
    apply (hdom x).trans
    apply (mul_le_mul_of_nonneg_left (power_exponential M hm j) hb).trans
    change b*(c*exp M)≤(b*c)*_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hb hc)
  have HI := hD.mono' hF.aestronglyMeasurable (ae_of_all _ H)
  refine ⟨HI,?_⟩
  have hh := (norm_integral_le_integral_norm (μ := P) F).trans (integral_mono HI.norm hD H)
  rw [Real.norm_eq_abs] at hh
  apply hh.trans
  rw [show (∫ x,D x ∂P)=(b*c)*((∫ x,exp |f x| ∂P)+∫ x,exp |g x| ∂P) by
    dsimp [D];rw [integral_const_mul,integral_add hf.integrable hg.integrable]]
  have hh' := mul_le_mul_of_nonneg_left (add_le_add hf.bound hg.bound) (mul_nonneg hb hc)
  calc
    _≤(b*c)*(2+2) := hh'
    _=b*expMomentConstant j := by unfold c expMomentConstant;ring

theorem exp_sub_one_global (x : ℝ) : |exp x-1|≤|x| * exp |x| := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,abs_of_nonneg (sub_nonneg.mpr (one_le_exp hx))]
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_nonneg x)
    rw [← exp_add,neg_add_cancel,exp_zero] at h
    linarith
  · rw [abs_of_nonpos hx,abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr hx))]
    have h := mul_le_mul_of_nonneg_left (one_le_exp (neg_nonneg.mpr hx)) (neg_nonneg.mpr hx)
    linarith [add_one_le_exp x]

/-- A global one-sided Taylor bound useful inside a Laplace integral. -/
theorem real_exp_remainder (x : ℝ) :
    exp x≤1+x+x^2/2+|x|^3*exp |x| := by
  by_cases hx : |x|≤1
  · have hh := Real.exp_bound (x := x) (n := 3) hx (by decide)
    have he : ∑ m ∈ Finset.range 3, x^m/m.factorial=1+x+x^2/2 := by
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.factorial_zero,
        Nat.factorial_one,Nat.factorial_two,pow_zero,pow_one,Nat.cast_one,Nat.cast_ofNat,div_one]
    rw [he] at hh
    norm_num at hh
    have H := (le_abs_self (exp x-(1+x+x^2/2))).trans hh
    nlinarith only [H,pow_nonneg (abs_nonneg x) 3,
      mul_le_mul_of_nonneg_left (one_le_exp (abs_nonneg x)) (pow_nonneg (abs_nonneg x) 3)]
  · have h1 : (1:ℝ)≤|x|^3 := by simpa using pow_le_pow_left₀ zero_le_one (le_of_not_ge hx) 3
    have h := (exp_le_exp.mpr (le_abs_self x)).trans (by simpa using mul_le_mul_of_nonneg_right h1 (exp_nonneg |x|))
    nlinarith [sq_nonneg (x+1)]

/-- The order-j mixed moment times the difference between the tilted and
untilted row weights is linear in the length of the tilt. -/
theorem mixed_perturbation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ} (hf : ExpMoment P f) (hg : ExpMoment P g)
    {a : ℝ} (ha : 0≤a) (ha' : a≤1/2) (j : ℕ) :
    let F x := (f x)^j*(exp (a*g x)-1)
    Integrable F P ∧ |∫ x, F x ∂P|≤a*expMomentConstant (j+1) := by
  have Hf := hf.measurable
  have Hg := hg.measurable
  apply mixed_envelope P hf hg (by fun_prop) (j+1) ha
  intro x
  let M := max |f x| |g x|
  have hm : 0≤M := (abs_nonneg _).trans (le_max_left _ _)
  have harg : |a*g x|≤M/2 := by
    rw [abs_mul,abs_of_nonneg ha]
    nlinarith only [mul_le_mul ha' (le_max_right |f x| |g x|) (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)]
  have he := exp_sub_one_global (a*g x)
  rw [abs_mul,abs_of_nonneg ha] at he
  rw [abs_mul,abs_pow]
  apply (mul_le_mul_of_nonneg_left he (pow_nonneg (abs_nonneg _) _)).trans
  have hA := pow_le_pow_left₀ (abs_nonneg _) (le_max_left |f x| |g x|) j
  have hB := mul_le_mul_of_nonneg_left (le_max_right |f x| |g x|) ha
  have hC := exp_le_exp.mpr harg
  rw [show |a*g x|=a*|g x| from (abs_mul _ _).trans (by rw [abs_of_nonneg ha])] at hC
  apply (mul_le_mul hA (mul_le_mul hB hC (exp_nonneg _) (mul_nonneg ha hm))
    (mul_nonneg (mul_nonneg ha (abs_nonneg _)) (exp_nonneg _)) (pow_nonneg hm _)).trans_eq
  dsimp only [M]
  rw [pow_succ]
  ring

end
end ConfidenceBalls.Raw
