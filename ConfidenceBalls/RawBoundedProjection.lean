module

public import ConfidenceBalls.RawBounded

/-! Variance and absolute third moments of a centered tilted projection
of an actual bounded observation. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The variance lower bound keeps its leading coefficient even though
the tilt changes the centering. The absolute third moment is controlled
by one power of the projection range times its original second moment. -/
theorem bounded_centered_moments (P : Measure Ω) [IsProbabilityMeasure P]
    {f Y : Ω → ℝ} (hf : Measurable f) (hY : Measurable Y)
    {k B : ℝ} (hk : ∀ᵐ x ∂P, |f x|≤k) (hB : ∀ᵐ x ∂P, |Y x|≤B)
    (hmean : ∫ x, Y x ∂P=0) :
    let Q := P.tilted f
    let D x := Y x-∫ y, Y y ∂Q
    exp (-2*k)*(∫ x, (Y x)^2 ∂P) ≤ (∫ x, (D x)^2 ∂Q) ∧
      (∫ x, (D x)^2 ∂Q)≤exp (2*k)*(∫ x, (Y x)^2 ∂P) ∧
      (∫ x, |D x|^3 ∂Q)≤2*B*(exp (2*k)*(∫ x, (Y x)^2 ∂P)) := by
  let Q := P.tilted f
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_tilted (bounded_weights P hf hk).1
  let m := ∫ x, Y x ∂Q
  let D x := Y x-m
  have hB' : ∀ᵐ x ∂Q, |Y x|≤B := (tilted_absolutelyContinuous _ _).ae_le hB
  have hB0 : 0≤B := by obtain ⟨x,hx⟩ := hB.exists;exact (abs_nonneg _).trans hx
  have hY2 : MemLp Y 2 P := MemLp.of_bound hY.aestronglyMeasurable B
    (by simpa only [Real.norm_eq_abs] using hB)
  have hY2' : MemLp Y 2 Q := MemLp.of_bound hY.aestronglyMeasurable B
    (by simpa only [Real.norm_eq_abs] using hB')
  have hm : |m|≤B := by
    have hh := (norm_integral_le_integral_norm (μ := Q) Y).trans
      (integral_mono_ae (hY2'.integrable one_le_two).norm (integrable_const B)
        (by filter_upwards [hB'] with x hx;exact (Real.norm_eq_abs _).trans_le hx))
    simpa only [m,Real.norm_eq_abs,integral_const,probReal_univ,one_smul] using hh
  have hD (x : Ω) (hx : |Y x|≤B) : |D x|≤2*B := by
    change |Y x-m|≤2*B
    linarith [abs_sub (Y x) m]
  have hD3 : MemLp D 3 Q := MemLp.of_bound (hY.sub_const _).aestronglyMeasurable (2*B)
    (by simpa only [Real.norm_eq_abs] using hB'.mono hD)
  have hD2 := (hY2.sub (memLp_const (μ := P) m)).integrable_sq
  have hD2' := (hY2'.sub (memLp_const (μ := Q) m)).integrable_sq
  have hlowP : (∫ x, Y x^2 ∂P) ≤ ∫ x, D x^2 ∂P := by
    have hl := variance_le_expectation_sq (μ := P) (hY.sub_const m).aestronglyMeasurable
    rw [variance_sub_const hY.aestronglyMeasurable,variance_eq_sub hY2,hmean,zero_pow (by decide : 2≠0),sub_zero] at hl
    exact hl
  have hvar : variance Y Q=∫ x, D x^2 ∂Q := variance_eq_integral hY.aemeasurable
  have hupper : (∫ x, D x^2 ∂Q)≤exp (2*k)*(∫ x, Y x^2 ∂P) := by
    rw [← hvar]
    exact (variance_le_expectation_sq hY.aestronglyMeasurable).trans
      (bounded_tilt_expect P hf hk hY2.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).2
  refine ⟨(mul_le_mul_of_nonneg_left hlowP (exp_nonneg _)).trans
    (bounded_tilt_expect P hf hk hD2 (ae_of_all _ fun _ => sq_nonneg _)).1,hupper,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hupper (by positivity : 0≤2*B))
  rw [← integral_const_mul]
  have hI : Integrable (fun x => |D x|^3) Q := by simpa only [Real.norm_eq_abs] using hD3.integrable_norm_pow'
  exact integral_mono_ae hI (hD2'.const_mul _) (hB'.mono (fun x hx => by
    change |D x|^3≤2*B*(D x)^2
    rw [pow_succ,sq_abs,mul_comm (D x^2)]
    exact mul_le_mul_of_nonneg_right (hD x hx) (sq_nonneg _)))

end
end ConfidenceBalls.Raw
