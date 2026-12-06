module

public import ConfidenceBalls.RawChar
public import ConfidenceBalls.TraceQuantileDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Gaussian smoothing written as an integral against a standard Gaussian
frequency. This gives a pointwise upper density comparison, including for
singular or lattice-valued input observations. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- At every spatial point, the expected unnormalized Gaussian smoothing
density is at most the Gaussian integral of the input characteristic
modulus. The identity before taking the absolute value uses Fubini with
a bounded integrand and is valid for every probability measure. -/
theorem gaussian_smoothing (P : Measure E) [IsProbabilityMeasure P] (z : E) (c : ℝ) :
    (∫ x, exp (-‖c • (z-x)‖^2/2) ∂P) ≤
      ∫ t, ‖charFun P (c • t)‖ ∂stdGaussian E := by
  let G := stdGaussian E
  let f (x t : E) := Complex.exp (⟪t,c • (z-x)⟫*Complex.I)
  have fG (x : E) :
      ∫ t, f x t ∂G = (exp (-‖c • (z-x)‖^2/2):ℝ) := by
    change charFun (stdGaussian E) (c • (z-x)) = _
    rw [charFun_stdGaussian]
    push_cast
    rfl
  have fP (t : E) :
      ∫ x, f x t ∂P = Complex.exp (⟪z,c • t⟫*Complex.I)*charFun P (-(c • t)) := by
    rw [charFun_apply,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add]
    dsimp only [f]
    congr 3
    rw [real_inner_smul_right,inner_sub_right,inner_neg_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_comm t z,real_inner_comm t x]
    ring
  have fint : Integrable (Function.uncurry f) (P.prod G) := by
    apply Integrable.mono' (integrable_const (1:ℝ))
      (show AEStronglyMeasurable (Function.uncurry f) (P.prod G) by dsimp [f,Function.uncurry];fun_prop)
    exact ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  have he : (↑(∫ x, exp (-‖c • (z-x)‖^2/2) ∂P) : ℂ) = ∫ t, ∫ x, f x t ∂P ∂G := by
    rw [← integral_complex_ofReal,← integral_integral_swap fint]
    exact integral_congr_ae (ae_of_all _ fun x => (fG x).symm)
  have hnorm := norm_integral_le_integral_norm (μ := G) (fun t => ∫ x, f x t ∂P)
  rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => (exp_pos _).le))] at hnorm
  refine hnorm.trans_eq (integral_congr_ae ?_)
  apply ae_of_all
  intro t
  change ‖∫ x, f x t ∂P‖=‖charFun P (c • t)‖
  rw [fP,Complex.norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,charFun_neg]
  simp

/-- The characteristic function of the actual scaled iid sum, with each
row distributed according to `P`. -/
theorem iid_char (P : Measure E) [IsProbabilityMeasure P] (n : ℕ) (s : ℝ) (t : E) :
    charFun ((Measure.pi (fun _ : Fin n => P)).map (fun x => s • ∑ i, x i)) t =
      (charFun P (s • t))^n := by
  rw [charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  have he (x : Fin n → E) : Complex.exp (⟪s • ∑ i, x i,t⟫*Complex.I)=
      ∏ i, Complex.exp (⟪x i,s • t⟫*Complex.I) := by
    rw [← Complex.exp_sum,real_inner_smul_left,sum_inner,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul]
    simp only [real_inner_smul_right]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin n) (x : E) => Complex.exp (⟪x,s • t⟫*Complex.I))]
  simp only [← charFun_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

variable {ι : Type*} [Fintype ι]

theorem standard_norm_moment {h : ℝ} (hh : h<1/2) :
    ∫ x, exp (h*‖x‖^2) ∂stdGaussian (EuclideanSpace ℝ ι) =
      exp (-(Fintype.card ι : ℝ)*log (1-2*h)/2) := by
  let v : ℝ≥0 := ⟨(1-2*h)⁻¹,inv_nonneg.mpr (by linarith)⟩
  have hv : 0<v := by exact_mod_cast (inv_pos.mpr (show 0<1-2*h by linarith))
  have he : Radial.optimalTilt v=h := by
    change (1-((1-2*h)⁻¹)⁻¹)/2=h
    rw [inv_inv]
    ring
  have hm := GaussianNorm.quadratic_moment (0:ι→ℝ) hv
  rw [he,show (v:ℝ)=(1-2*h)⁻¹ from rfl] at hm
  rw [← map_pi_eq_stdGaussian,integral_map (by fun_prop) (by fun_prop)]
  change (∫ x, exp (h*‖WithLp.toLp 2 x‖^2) ∂GaussianNorm.law (0:ι→ℝ))=_
  simpa [EuclideanSpace.real_norm_sq_eq,GaussianNorm.normSq,log_inv,mul_neg,neg_mul] using hm

/-- Two explicit Gaussian integrals control the low and high frequencies
in the tilted density. The residual term is exponentially small in the
squared cutoff. -/
theorem smoothing_cutoff (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (z : EuclideanSpace ℝ ι) (c : ℝ) {a H : ℝ} (ha : 0≤a)
    (hlocal : ∀ t : EuclideanSpace ℝ ι, ‖t‖^2≤H →
      ‖charFun P (c • t)‖≤exp (-(a/2)*‖t‖^2)) :
    (∫ x, exp (-‖c • (z-x)‖^2/2) ∂P) ≤
      exp (-(Fintype.card ι : ℝ)*log (1+a)/2) +
      exp ((Fintype.card ι : ℝ)*log 2/2-H/4) := by
  let G := stdGaussian (EuclideanSpace ℝ ι)
  have hlo := standard_norm_moment (ι := ι) (h := -(a/2)) (by linarith)
  have hhi := standard_norm_moment (ι := ι) (h := 1/4) (by norm_num)
  rw [show 1-2*(-(a/2))=1+a by ring] at hlo
  rw [show (1:ℝ)-2*(1/4)=2⁻¹ by norm_num,log_inv,neg_mul_neg] at hhi
  have hInt₁ : Integrable (fun x : EuclideanSpace ℝ ι => exp (-(a/2)*‖x‖^2)) G :=
    Integrable.of_integral_ne_zero (hlo.trans_ne (exp_pos _).ne')
  have hInt₂ : Integrable (fun x : EuclideanSpace ℝ ι => exp ((1/4)*‖x‖^2)) G :=
    Integrable.of_integral_ne_zero (hhi.trans_ne (exp_pos _).ne')
  have hInt : Integrable (fun t => ‖charFun P (c • t)‖) G :=
    Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
      (ae_of_all _ fun t => by simpa using (norm_charFun_le_one (μ := P) (c • t)))
  apply (gaussian_smoothing P z c).trans
  calc
    _ ≤ ∫ t, exp (-(a/2)*‖t‖^2)+exp (-H/4)*exp ((1/4)*‖t‖^2) ∂G := by
      apply integral_mono hInt (hInt₁.add (hInt₂.const_mul _))
      intro t
      by_cases hg : ‖t‖^2≤H
      · exact (hlocal t hg).trans (le_add_of_nonneg_right (by positivity))
      · apply (norm_charFun_le_one (μ := P) _).trans
        apply le_trans _ (le_add_of_nonneg_left (exp_pos _).le)
        change 1≤exp (-H/4)*exp ((1/4)*‖t‖^2)
        rw [← exp_add]
        exact one_le_exp (by linarith)
    _ = _ := by
      rw [integral_add hInt₁ (hInt₂.const_mul _),integral_const_mul,hlo,hhi,← exp_add]
      congr 2
      ring

end
end ConfidenceBalls.Raw
