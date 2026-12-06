module

public import ConfidenceBalls.TraceTails
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Algebra.Order.Star.Real

/-! Linear images and orthogonal coordinates for multivariate Gaussians,
including semidefinite covariance and arbitrary location. -/

@[expose] public section

namespace ConfidenceBalls.TraceGaussian

open MeasureTheory ProbabilityTheory Set Real Matrix
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.L2Operator

noncomputable section

abbrev E (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq η]

def mat (K : Matrix κ ι ℝ) : E ι →L[ℝ] E κ := (Matrix.toEuclideanLin K).toContinuousLinearMap

omit [DecidableEq κ] in
theorem mat_apply (K : Matrix κ ι ℝ) (x : E ι) : mat K x = WithLp.toLp 2 (K *ᵥ x) := rfl

omit [DecidableEq η] in
theorem mat_mul (H : Matrix η κ ℝ) (K : Matrix κ ι ℝ) (x : E ι) :
    mat (H*K) x = mat H (mat K x) := by
  simp only [mat_apply,mulVec_mulVec]

theorem mat_one (x : E ι) : mat (1 : Matrix ι ι ℝ) x = x := by simp [mat_apply]

theorem inner_mat (x : E ι) (K : Matrix κ ι ℝ) (y : E κ) :
    ⟪mat K x,y⟫=⟪x,mat Kᵀ y⟫ := by
  simp only [mat_apply,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rw [dotProduct_comm (Kᵀ *ᵥ ⇑y),dotProduct_transpose_mulVec]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem cov_image (K : Matrix κ ι ℝ) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    (K*C*Kᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial,transpose_transpose] using hC.conjTranspose_mul_mul_same Kᵀ

theorem translate (m a : E ι) (C : Matrix ι ι ℝ) :
    MeasurePreserving (fun x : E ι => a+x) (multivariateGaussian m C) (multivariateGaussian (a+m) C) := by
  refine ⟨by fun_prop,?_⟩
  rw [multivariateGaussian, multivariateGaussian,Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def,add_assoc]

theorem charFun_mat (μ : Measure (E ι)) (K : Matrix κ ι ℝ) (t : E κ) :
    charFun (μ.map (mat K)) t = charFun μ (mat Kᵀ t) := by
  rw [charFun_apply,charFun_apply,integral_map (mat K).continuous.measurable.aemeasurable (by fun_prop)]
  simp_rw [inner_mat]

theorem linear_image (K : Matrix κ ι ℝ) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (m : E ι) :
    MeasurePreserving (mat K) (multivariateGaussian m C) (multivariateGaussian (mat K m) (K*C*Kᵀ)) := by
  refine ⟨(mat K).continuous.measurable,Measure.ext_of_charFun ?_⟩
  funext t
  rw [charFun_mat,charFun_multivariateGaussian hC,charFun_multivariateGaussian (cov_image K hC)]
  have he : ⟪mat Kᵀ t,m⟫=⟪t,mat K m⟫ := by rw [inner_mat,transpose_transpose]
  rw [he]
  have hquad : (mat Kᵀ t) ⬝ᵥ C *ᵥ (mat Kᵀ t) = t ⬝ᵥ (K*C*Kᵀ) *ᵥ t := by
    change (Kᵀ *ᵥ ⇑t) ⬝ᵥ C *ᵥ (Kᵀ *ᵥ ⇑t) = _
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_comm (Kᵀ *ᵥ ⇑t),dotProduct_transpose_mulVec]
  rw [hquad]

theorem unit_linear_image (K : Matrix κ ι ℝ) (m : E ι) :
    MeasurePreserving (mat K) (multivariateGaussian m (1 : Matrix ι ι ℝ))
      (multivariateGaussian (mat K m) (K*Kᵀ)) := by
  simpa using linear_image K Matrix.PosSemidef.one m

theorem diag_action (v : ι → ℝ) (x : E ι) (i : ι) : mat (diagonal v) x i = v i*x i := by
  simp [mat_apply,mulVec_diagonal]

theorem inner_mat_comm (K : Matrix ι ι ℝ) (x y : E ι) : ⟪x,mat K y⟫ = x ⬝ᵥ K *ᵥ y :=
  Matrix.inner_toEuclideanCLM K x y

theorem spectral_factor {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
    C = U*diagonal hC.isHermitian.eigenvalues*Uᵀ := by
  simpa only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id,Function.id_comp] using hC.isHermitian.spectral_theorem

theorem unitary_left {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
    Uᵀ*U=1 := by
  simpa only [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary

theorem unitary_right {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
    U*Uᵀ=1 := by
  simpa only [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
    (show (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)*star (hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) = 1 from Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary)

theorem unitary_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ) (hU : Uᵀ*U=1)
    (x : E ι) : ‖mat U x‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,inner_mat,← mat_mul,hU,mat_one,real_inner_self_eq_norm_sq]

end
end ConfidenceBalls.TraceGaussian
