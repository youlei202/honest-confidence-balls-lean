module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

/-! A quantitative characteristic-function estimate for an actual row
distribution with finite directional third moment. It remains applicable
after tilting and centering. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

noncomputable section

/-- A global third-order remainder on the imaginary axis. No boundedness
or nonlattice assumption on the row law is needed. -/
theorem imaginary_remainder (x : ℝ) :
    ‖Complex.exp (x*Complex.I)-(1+x*Complex.I-(x:ℂ)^2/2)‖ ≤ 4*|x|^3 := by
  let z : ℂ := x*Complex.I
  have hz : ‖z‖=|x| := by simp [z,Real.norm_eq_abs]
  by_cases hx : |x|≤1
  · have h := Complex.exp_bound (x := z) (n := 3) (hz.trans_le hx) (by decide)
    have he : ∑ m ∈ Finset.range 3, z^m/m.factorial=1+x*Complex.I-(x:ℂ)^2/2 := by
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.factorial_zero,Nat.factorial_one,
        Nat.factorial_two,pow_zero,pow_one,Nat.cast_one,Nat.cast_ofNat,div_one,z,mul_pow,Complex.I_sq]
      ring
    rw [he,hz] at h
    norm_num at h
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  · have hf := norm_sub_le (Complex.exp z) (1+z-(x:ℂ)^2/2)
    have h₁ := norm_sub_le (1+z) ((x:ℂ)^2/2)
    have h₂ := norm_add_le (1:ℂ) z
    rw [show ‖Complex.exp z‖=1 from Complex.norm_exp_ofReal_mul_I x] at hf
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖=2 by norm_num] at h₁
    rw [norm_one,hz] at h₂
    have hh := le_of_lt (lt_of_not_ge hx)
    have hsq := pow_le_pow_left₀ zero_le_one hh 2
    have hc := mul_le_mul_of_nonneg_right hh (sq_nonneg |x|)
    change ‖Complex.exp z-(1+z-(x:ℂ)^2/2)‖≤_
    nlinarith [mul_le_mul_of_nonneg_right hh (abs_nonneg x)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

def moment2 (P : Measure E) (t : E) := ∫ x, ⟪x,t⟫^2 ∂P
def moment3 (P : Measure E) (t : E) := ∫ x, |⟪x,t⟫|^3 ∂P

/-- A centered projection with variance at most two gives the Gaussian
quadratic exponent up to an explicit third-moment remainder. -/
theorem row_characteristic (P : Measure E) [IsProbabilityMeasure P] (t : E)
    (hmem : MemLp (fun x => ⟪x,t⟫) 3 P) (hmean : ∫ x, ⟪x,t⟫ ∂P=0)
    (hvar : moment2 P t≤2) :
    ‖charFun P t‖ ≤ exp (-moment2 P t/2+4*moment3 P t) := by
  let Y (x : E) := ⟪x,t⟫
  let poly (x : E) : ℂ := 1+(Y x:ℂ)*Complex.I-(Y x:ℂ)^2/2
  let f (x : E) : ℂ := Complex.exp ((Y x:ℂ)*Complex.I)
  have hy : Integrable Y P := hmem.integrable (by norm_num)
  have hy₂ : Integrable (fun x => Y x^2) P :=
    (memLp_two_iff_integrable_sq (by dsimp [Y];fun_prop)).mp (hmem.mono_exponent (by norm_num))
  have hy₃ : Integrable (fun x => |Y x|^3) P := by
    simpa only [Real.norm_eq_abs] using hmem.integrable_norm_pow'
  have hf : Integrable f P := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (by dsimp [f,Y];fun_prop)
    exact ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have h₂ := hy₂.ofReal (𝕜 := ℂ)
  change Integrable (fun x => (((Y x)^2:ℝ):ℂ)) P at h₂
  simp only [Complex.ofReal_pow] at h₂
  have hp : Integrable poly P := ((integrable_const _).add (hy.ofReal.mul_const Complex.I)).sub (h₂.div_const 2)
  have hi : ∫ x, poly x ∂P = (1-moment2 P t/2:ℝ) := by
    have hfirst : Integrable (fun x => (1:ℂ)+(Y x:ℂ)*Complex.I) P :=
      (integrable_const _).add (hy.ofReal.mul_const Complex.I)
    dsimp only [poly]
    rw [integral_sub hfirst (h₂.div_const 2),integral_add (f := fun _ : E => (1:ℂ)) (g := fun x => (Y x:ℂ)*Complex.I) (integrable_const _) (hy.ofReal.mul_const Complex.I),
      integral_mul_const,integral_div,integral_complex_ofReal]
    simp [← Complex.ofReal_pow,integral_complex_ofReal,Y,hmean,moment2]
  have hdelta : ‖∫ x, f x-poly x ∂P‖≤4*moment3 P t := by
    apply (norm_integral_le_integral_norm _).trans
    rw [moment3,← integral_const_mul]
    exact integral_mono (hf.sub hp).norm (hy₃.const_mul 4) (fun x => imaginary_remainder _)
  have hid : charFun P t=(∫ x, f x-poly x ∂P)+∫ x, poly x ∂P := by
    rw [integral_sub hf hp,sub_add_cancel]
    rfl
  calc
    ‖charFun P t‖ ≤ ‖∫ x, f x-poly x ∂P‖+‖∫ x, poly x ∂P‖ := by rw [hid];exact norm_add_le _ _
    _ ≤ 4*moment3 P t+(1-moment2 P t/2) := by
      rw [hi,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤1-moment2 P t/2)]
      exact add_le_add_left hdelta _
    _ ≤ _ := by linarith [Real.add_one_le_exp (-moment2 P t/2+4*moment3 P t)]

theorem row_power (P : Measure E) [IsProbabilityMeasure P] (t : E) (n : ℕ) {η a r : ℝ}
    (hmem : MemLp (fun x => ⟪x,t⟫) 3 P) (hmean : ∫ x, ⟪x,t⟫ ∂P=0)
    (hvar : moment2 P t≤2) (hlo : (1-η)*‖t‖^2≤moment2 P t)
    (hm3 : moment3 P t≤a*‖t‖^3) (ht : a*‖t‖≤r) :
    ‖charFun P t‖^n ≤ exp (-(1-η-8*r)*(n:ℝ)*‖t‖^2/2) := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (row_characteristic P t hmem hmean hvar) n
  rw [← Real.exp_nat_mul] at hh
  apply hh.trans
  apply Real.exp_le_exp.mpr
  have h₃ : moment3 P t≤r*‖t‖^2 := by
    nlinarith only [hm3,mul_le_mul_of_nonneg_right ht (sq_nonneg ‖t‖)]
  have he : -moment2 P t/2+4*moment3 P t≤-(1-η-8*r)*‖t‖^2/2 := by nlinarith only [hlo,h₃]
  nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n : (0:ℝ)≤n)]

end
end ConfidenceBalls.Raw
