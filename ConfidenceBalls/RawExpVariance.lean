module

public import ConfidenceBalls.RawExpMoments

/-! The leading variance and the absolute third central moment after a
small row tilt, directly from the original exponential moment hypothesis. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem tilted_abs_moment (P : Measure Ω) [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : ExpMoment P f) (hg : ExpMoment P g) (hmean : ∫ x, g x ∂P=0)
    {a : ℝ} (ha : 0≤a) (ha' : a≤1/2) (j : ℕ) :
    let Q := P.tilted (fun x => a*g x)
    Integrable (fun x => |f x|^j) Q ∧ (∫ x, |f x|^j ∂Q)≤expMomentConstant j := by
  let M := ∫ x,exp (a*g x) ∂P
  obtain ⟨hi,hM,_⟩ := exp_mgf P hg hmean ha ha'
  have H := weighted_absolute P hf hg ha ha' j
  refine ⟨(integrable_tilted_iff hi _).2 (by simpa only [smul_eq_mul,mul_comm] using H.1),?_⟩
  rw [integral_tilted]
  have hid : (∫ x, (exp (a*g x)/(∫ y,exp (a*g y) ∂P)) • |f x|^j ∂P)=
      (∫ x, |f x|^j*exp (a*g x) ∂P)/M := by
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun x => by change exp (a*g x)/M*|f x|^j=_;ring)
  rw [hid]
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hM)).2
  exact H.2.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hM (by unfold expMomentConstant;positivity : 0≤expMomentConstant j))

private theorem abs_sub_cube (x y : ℝ) : |x-y|^3≤8*(|x|^3+|y|^3) := by
  let M := max |x| |y|
  have hm : 0≤M := (abs_nonneg _).trans (le_max_left _ _)
  have he : |x-y|≤2*M := by linarith only [abs_sub x y,le_max_left |x| |y|,le_max_right |x| |y|]
  have hg := pow_le_pow_left₀ (abs_nonneg _) he 3
  have hh : M^3≤|x|^3+|y|^3 := by
    rcases le_total |x| |y| with h|h
    · rw [show M=|y| from max_eq_right h];linarith [pow_nonneg (abs_nonneg x) 3]
    · rw [show M=|x| from max_eq_left h];linarith [pow_nonneg (abs_nonneg y) 3]
  nlinarith only [hg,hh]

/-- Row projections divided by their common exponential scale satisfy
a linear-in-the-tilt bound on variance distortion and a uniform third
absolute central moment bound. -/
theorem centered_exp_moments (P : Measure Ω) [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : ExpMoment P f) (hg : ExpMoment P g) (hf₀ : ∫ x, f x ∂P=0)
    (hg₀ : ∫ x, g x ∂P=0) {a : ℝ} (ha : 0≤a) (ha' : a≤1/2) :
    let Q := P.tilted (fun x => a*g x)
    let m := ∫ x, f x ∂Q
    MemLp f 3 Q ∧
      (∫ x,f x^2 ∂P)-1500*a≤(∫ x,(f x-m)^2 ∂Q) ∧
      (∫ x,(f x-m)^2 ∂Q)≤(∫ x,f x^2 ∂P)+192*a ∧
      (∫ x,|f x-m|^3 ∂Q)≤300000 := by
  let Q := P.tilted (fun x => a*g x)
  let m := ∫ x, f x ∂Q
  let M := ∫ x, exp (a*g x) ∂P
  obtain ⟨hi,hM,_⟩ := exp_mgf P hg hg₀ ha ha'
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_tilted hi
  have Hm : 1≤M := hM
  have HM : M≤1+8*a := by
    have H := (mixed_perturbation P hg hg ha ha' 0).2
    simp only [pow_zero,one_mul] at H
    rw [integral_sub hi (integrable_const 1),integral_const,probReal_univ,one_smul] at H
    have h := (le_abs_self _).trans H
    norm_num [expMomentConstant] at h
    linarith
  have hma : |m|≤32*a := by
    have h := (tilted_difference P hf hg ha ha' 1).2
    simp only [pow_one,hf₀,sub_zero] at h
    change |M*m|≤_ at h
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans Hm)] at h
    norm_num [expMomentConstant] at h
    nlinarith only [h,mul_le_mul_of_nonneg_right Hm (abs_nonneg m)]
  have hs : (∫ x,f x^2 ∂Q)≤32 := by
    have H := (tilted_abs_moment P hf hg hg₀ ha ha' 2).2
    norm_num [expMomentConstant,sq_abs] at H
    exact H
  have hsn : (0:ℝ)≤∫ x,f x^2 ∂Q := integral_nonneg fun _ => sq_nonneg _
  have hx := (tilted_difference P hf hg ha ha' 2).2
  change |M*(∫ x,f x^2 ∂Q)-(∫ x,f x^2 ∂P)|≤_ at hx
  norm_num [expMomentConstant] at hx
  obtain ⟨hxl,hxu⟩ := abs_le.mp hx
  have hvarUpper : (∫ x,f x^2 ∂Q)≤(∫ x,f x^2 ∂P)+192*a := by
    nlinarith only [hxu,mul_le_mul_of_nonneg_right Hm hsn]
  have hvarLower : (∫ x,f x^2 ∂P)-448*a≤(∫ x,f x^2 ∂Q) := by
    nlinarith only [hxl,mul_le_mul_of_nonneg_right HM hsn,mul_le_mul_of_nonneg_left hs ha]
  obtain ⟨h3,hm3⟩ := tilted_abs_moment P hf hg hg₀ ha ha' 3
  change Integrable (fun x => |f x|^3) Q at h3
  have hmem : MemLp f 3 Q := by
    apply (integrable_norm_rpow_iff (p := 3) hf.measurable.aestronglyMeasurable (by norm_num) (by norm_num)).1
    simpa [Real.norm_eq_abs] using h3
  have hvar := variance_eq_integral (μ := Q) hf.measurable.aemeasurable
  rw [variance_eq_sub (hmem.mono_exponent (by norm_num : (2:ℝ≥0∞)≤3))] at hvar
  change (∫ x,f x^2 ∂Q)-m^2=(∫ x,(f x-m)^2 ∂Q) at hvar
  have hmle : |m|≤32 := by linarith only [hma,ha']
  have hm2 : m^2≤1024*a := by
    nlinarith only [mul_le_mul hma hmle (abs_nonneg m) (mul_nonneg (by norm_num : (0:ℝ)≤32) ha),sq_abs m]
  refine ⟨hmem,by linarith only [hvar,hvarLower,hm2,ha],by linarith only [hvar,hvarUpper,sq_nonneg m],?_⟩
  have hD : MemLp (fun x => f x-m) 3 Q := hmem.sub (memLp_const (μ := Q) m)
  have hD₃ : Integrable (fun x => |f x-m|^3) Q := by simpa only [Real.norm_eq_abs] using hD.integrable_norm_pow'
  have hI : Integrable (fun x => |f x|^3+|m|^3) Q := h3.add (integrable_const _)
  have hh := integral_mono hD₃ (hI.const_mul 8) (fun x => abs_sub_cube (f x) m)
  change _ ≤ ∫ x,8*(|f x|^3+|m|^3) ∂Q at hh
  rw [integral_const_mul,integral_add h3 (integrable_const _),integral_const,probReal_univ,one_smul] at hh
  change (∫ x,|f x|^3 ∂Q)≤expMomentConstant 3 at hm3
  norm_num [expMomentConstant] at hm3
  nlinarith only [hh,hm3,pow_le_pow_left₀ (abs_nonneg _) hmle 3]

end
end ConfidenceBalls.Raw
