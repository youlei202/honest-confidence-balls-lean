module

public import ConfidenceBalls.RawExpEnvelope

/-! Sharp leading term of the moment generating function of an unbounded
row satisfying the directional exponential-moment condition. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every absolute directional moment under a small exponential tilt
is bounded uniformly in dimension, including for dependent projections. -/
theorem weighted_absolute (P : Measure Ω) {f g : Ω → ℝ}
    (hf : ExpMoment P f) (hg : ExpMoment P g) {a : ℝ} (ha : 0≤a) (ha' : a≤1/2) (j : ℕ) :
    let F x := |f x|^j*exp (a*g x)
    Integrable F P ∧ ∫ x, F x ∂P≤expMomentConstant j := by
  have Hf := hf.measurable
  have Hg := hg.measurable
  have H := mixed_envelope P hf hg (F := fun x => |f x|^j*exp (a*g x)) (by fun_prop) j zero_le_one (by
    intro x
    let M := max |f x| |g x|
    have hm : 0≤M := (abs_nonneg _).trans (le_max_left _ _)
    have harg : a*g x≤M/2 := by
      have hh := (mul_le_mul_of_nonneg_left (le_abs_self (g x)) ha).trans
        (mul_le_mul ha' (le_max_right |f x| |g x|) (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2))
      linarith
    change abs (|f x|^j*exp (a*g x)) ≤ 1*(exp (M/2)*M^j)
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (exp_nonneg _)),one_mul,mul_comm (exp _)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left |f x| |g x|) _) (exp_le_exp.mpr harg)
      (exp_nonneg _) (pow_nonneg hm _))
  exact ⟨H.1,(le_abs_self _).trans (H.2.trans_eq (one_mul _))⟩

theorem absolute_moment (P : Measure Ω) {f : Ω → ℝ} (hf : ExpMoment P f) (j : ℕ) :
    Integrable (fun x => |f x|^j) P ∧ ∫ x, |f x|^j ∂P≤expMomentConstant j := by
  simpa only [zero_mul,exp_zero,mul_one] using weighted_absolute P hf hf (a := 0) le_rfl (by norm_num) j

theorem exp_mgf (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : ExpMoment P g)
    (hmean : ∫ x, g x ∂P=0) {a : ℝ} (ha : 0≤a) (ha' : a≤1/2) :
    let M := ∫ x, exp (a*g x) ∂P
    Integrable (fun x => exp (a*g x)) P ∧ 1≤M ∧
      M≤1+a^2*(∫ x, (g x)^2 ∂P)/2+a^3*expMomentConstant 3 := by
  have H := hg.measurable
  have hi : Integrable (fun x => exp (a*g x)) P := by
    simpa only [pow_zero,one_mul] using (weighted_absolute P hg hg ha ha' 0).1
  have h1i : Integrable g P := by
    have hh := (absolute_moment P hg 1).1
    apply hh.mono' H.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp [Real.norm_eq_abs]
  have h2i : Integrable (fun x => (g x)^2) P := by
    simpa only [sq_abs] using (absolute_moment P hg 2).1
  have hgabs : ExpMoment P (fun x => |g x|) := ⟨by fun_prop,by simpa only [abs_abs] using hg.integrable,
    by simpa only [abs_abs] using hg.bound⟩
  have hr := weighted_absolute P hg hgabs ha ha' 3
  have h1 : Integrable (fun x => 1+a*g x) P := (integrable_const _).add (h1i.const_mul _)
  have he1 : (∫ x,1+a*g x ∂P)=1 := by rw [integral_add (integrable_const _) (h1i.const_mul _),integral_const_mul,hmean];simp
  have hl := integral_mono h1 hi (fun x => (add_comm 1 (a*g x)).trans_le (add_one_le_exp _))
  have h2 : Integrable (fun x => 1+a*g x+a^2/2*g x^2) P := h1.add (h2i.const_mul _)
  have hraw (x : Ω) : exp (a*g x)≤1+a*g x+a^2/2*g x^2+a^3*(|g x|^3*exp (a*|g x|)) := by
    have hh := real_exp_remainder (a*g x)
    rw [abs_mul,abs_of_nonneg ha,mul_pow,mul_pow] at hh
    nlinarith only [hh]
  have hup := integral_mono hi (h2.add (hr.1.const_mul (a^3))) hraw
  simp only [Pi.add_apply] at hup
  rw [integral_add h2 (hr.1.const_mul (a^3)),integral_add h1 (h2i.const_mul _),he1,
    integral_const_mul,integral_const_mul] at hup
  refine ⟨hi,he1.symm.trans_le hl,?_⟩
  nlinarith only [hup,mul_le_mul_of_nonneg_left hr.2 (pow_nonneg ha 3)]

private theorem pow_weighted (P : Measure Ω) {f g : Ω → ℝ}
    (hf : ExpMoment P f) (hg : ExpMoment P g) {a : ℝ} (ha : 0≤a) (ha' : a≤1/2) (j : ℕ) :
    Integrable (fun x => f x^j*exp (a*g x)) P := by
  have Hf := hf.measurable
  have Hg := hg.measurable
  apply (weighted_absolute P hf hg ha ha' j).1.mono' (by fun_prop)
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (exp_nonneg _)]

/-- The expected order-j projection under a tilt, multiplied by its
normalizing constant, differs from the original moment by O(a).
The bound is quantitative even in the absence of the tilt-mean inverse. -/
theorem tilted_difference (P : Measure Ω) [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : ExpMoment P f) (hg : ExpMoment P g) {a : ℝ} (ha : 0≤a) (ha' : a≤1/2) (j : ℕ) :
    let M := ∫ x, exp (a*g x) ∂P
    let Q := P.tilted (fun x => a*g x)
    Integrable (fun x => f x^j) Q ∧
      |M*(∫ x, f x^j ∂Q)-(∫ x, f x^j ∂P)|≤a*expMomentConstant (j+1) := by
  let M := ∫ x, exp (a*g x) ∂P
  let Q := P.tilted (fun x => a*g x)
  have hi : Integrable (fun x => exp (a*g x)) P := by
    simpa only [pow_zero,one_mul] using (weighted_absolute P hg hg ha ha' 0).1
  have hM : 0<M := integral_exp_pos hi
  have hI := pow_weighted P hf hg ha ha' j
  have hI₀ : Integrable (fun x => f x^j) P := by
    simpa only [zero_mul,exp_zero,mul_one] using pow_weighted P hf hg (a := 0) le_rfl (by norm_num) j
  have hQ : Integrable (fun x => f x^j) Q := by
    apply (integrable_tilted_iff hi _).2
    simpa only [smul_eq_mul,mul_comm] using hI
  refine ⟨hQ,?_⟩
  have hid : M*(∫ x, f x^j ∂Q)=∫ x, (f x)^j*exp (a*g x) ∂P := by
    rw [show Q=P.tilted (fun x => a*g x) from rfl,integral_tilted,← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    change M*(exp (a*g x)/M*f x^j)=_
    field_simp [hM.ne']
  change |M*(∫ x, f x^j ∂Q)-(∫ x, f x^j ∂P)|≤_
  rw [hid,← integral_sub hI hI₀]
  have h := (mixed_perturbation P hf hg ha ha' j).2
  convert h using 3
  ext x
  ring

end
end ConfidenceBalls.Raw
