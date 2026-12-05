module

public import ConfidenceBalls.LowRankTails
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Exact latent-noise representation at the rank of the covariance,
including deterministic coordinates. -/

@[expose] public section

namespace ConfidenceBalls.RankFactor

open MeasureTheory ProbabilityTheory Module Matrix Set
open scoped ENNReal RealInnerProductSpace MatrixOrder

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The probability of a squared-norm event depends only on the Hilbert-space rank. -/
theorem radial_law (B : Set ℝ) (hB : MeasurableSet B) :
    (stdGaussian E) {x : E | ‖x‖^2 ∈ B} =
    (GaussianNorm.law (0 : Fin (finrank ℝ E) → ℝ)) {x | GaussianNorm.normSq x ∈ B} := by
  let e := (stdOrthonormalBasis ℝ E).repr
  have he := stdGaussian_map e
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin (finrank ℝ E)) | ‖x‖^2 ∈ B} :=
    hB.preimage (f := fun x => ‖x‖^2) (by fun_prop)
  have h₁ : (stdGaussian E) {x : E | ‖x‖^2 ∈ B} =
      (stdGaussian (EuclideanSpace ℝ (Fin (finrank ℝ E)))) {x | ‖x‖^2 ∈ B} := by
    rw [← he, Measure.map_apply e.continuous.measurable hm]
    congr 1
    ext x
    simp
  rw [h₁, ← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) hm]
  unfold GaussianNorm.law
  congr 1
  ext x
  simp [EuclideanSpace.real_norm_sq_eq, GaussianNorm.normSq]

/-- The standard Gaussian projected onto a subspace, as a law on the subspace. -/
theorem project_standard (S : Submodule ℝ E) :
    (stdGaussian E).map S.orthogonalProjectionOnto = stdGaussian S := by
  apply Measure.ext_of_charFun
  funext t
  calc
    _ = charFun (stdGaussian E) (t : E) := by
      rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
      simp
    _ = _ := by simp [charFun_stdGaussian]

variable {O : Type*} [NormedAddCommGroup O] [NormedSpace ℝ O] [MeasurableSpace O] [BorelSpace O]

def active (A : E →L[ℝ] O) : Submodule ℝ E := A.kerᗮ

def compressed (A : E →L[ℝ] O) : active A →L[ℝ] O := A.comp (active A).subtypeL

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace O] [BorelSpace O] in
theorem active_rank (A : E →L[ℝ] O) :
    finrank ℝ (active A) = finrank ℝ (LinearMap.range A.toLinearMap) := by
  have h := A.ker.finrank_add_finrank_orthogonal
  have h' := A.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ A.kerᗮ = _
  change _ + finrank ℝ A.ker = _ at h'
  omega

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace O] [BorelSpace O] in
theorem compressed_apply (A : E →L[ℝ] O) (x : E) :
    compressed A ((active A).orthogonalProjectionOnto x) = A x := by
  have h := (active A).sub_starProjection_mem_orthogonal x
  change x-(active A).starProjection x ∈ A.kerᗮᗮ at h
  rw [A.ker.orthogonal_orthogonal] at h
  change A (x-(active A).starProjection x) = 0 at h
  rw [map_sub,sub_eq_zero] at h
  exact h.symm

theorem compressed_law (A : E →L[ℝ] O) (μ : O) :
    (stdGaussian E).map (fun x => μ+A x) =
    (stdGaussian (active A)).map (fun y => μ+compressed A y) := by
  rw [← project_standard (active A), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [compressed_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sqrtMap (S : Matrix ι ι ℝ) := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)

theorem sqrt_rank {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    finrank ℝ (active (sqrtMap S)) = S.rank := by
  rw [active_rank]
  have hs : (CFC.sqrt S).IsHermitian := (CFC.sqrt_nonneg S).isSelfAdjoint
  have hr := Matrix.rank_conjTranspose_mul_self (CFC.sqrt S)
  rw [hs.eq, CFC.sqrt_mul_sqrt_self S hS.nonneg] at hr
  rw [hr, (CFC.sqrt S).rank_eq_finrank_range_toLin
    (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis]
  rfl

theorem gaussian_rank_representation (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    finrank ℝ (active (sqrtMap S)) = S.rank ∧
    multivariateGaussian μ S =
      (stdGaussian (active (sqrtMap S))).map (fun y => μ+compressed (sqrtMap S) y) :=
  ⟨sqrt_rank hS, compressed_law (sqrtMap S) μ⟩

end
end ConfidenceBalls.RankFactor
