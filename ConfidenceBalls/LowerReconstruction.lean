module

public import ConfidenceBalls.Transfer
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section

/-!
# Exact reconstruction in a finite-dimensional Gaussian shift

When all possible whitened means lie in a known linear subspace, its
orthogonal projection is sufficient. The reconstruction kernel draws fresh
noise on the orthogonal complement and adds it to the supplied projection.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory RealInnerProductSpace

namespace ConfidenceBalls.Transfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Orthogonal projections are self-adjoint, so they can be moved to the
frequency variable of the characteristic function. -/
theorem charFun_map_projection (μ : Measure E) (S : Submodule ℝ E) (t : E) :
    charFun (μ.map S.starProjection) t = charFun μ (S.starProjection t) := by
  rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [S.inner_starProjection_left_eq_right]

/-- Generate residual noise independently of the observed Gaussian projection. -/
noncomputable def restoreProjection (S : Submodule ℝ E) : Kernel E E :=
  Kernel.deterministic (fun p : E × E ↦ p.1 + p.2) (by fun_prop) ∘ₖ
    (Kernel.id ×ₖ Kernel.const E ((stdGaussian E).map Sᗮ.starProjection))

instance (S : Submodule ℝ E) : IsMarkovKernel (restoreProjection S) := by
  unfold restoreProjection
  infer_instance

/-- The kernel restores the full experiment for *every* shift in the same
subspace. For Gaussian iid rows in whitened coordinates the subspace is
the space of repeated means and the residual is a centered fresh sample. -/
theorem restoreProjection_exact (S : Submodule ℝ E) (θ : E) (hθ : θ ∈ S) :
    restoreProjection S ∘ₘ (((stdGaussian E).map (θ + ·)).map S.starProjection) =
      (stdGaussian E).map (θ + ·) := by
  rw [restoreProjection, ← Measure.comp_assoc, Measure.deterministic_comp_eq_map,
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const]
  apply Measure.ext_of_charFun
  rw [charFun_map_add_prod_eq_mul]
  ext t : 1
  simp only [Pi.mul_apply, charFun_map_projection, charFun_map_const_add, charFun_stdGaussian]
  have hip : ⟪θ, S.starProjection t⟫ = ⟪θ, t⟫ := by
    rw [← S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr hθ]
  have hpyth : (‖t‖ : ℂ) ^ 2 = (‖S.starProjection t‖ : ℂ) ^ 2 +
      (‖Sᗮ.starProjection t‖ : ℂ) ^ 2 := by
    exact_mod_cast S.norm_sq_eq_add_norm_sq_starProjection t
  rw [hip, mul_right_comm, ← Complex.exp_add, hpyth]
  congr 2
  ring

section Rows

variable {I V : Type*} [Fintype I] [Nonempty I] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Product Hilbert space of a finite sample of vector observations. -/
abbrev Rows (I V : Type*) [Fintype I] := PiLp 2 (fun _ : I ↦ V)

/-- Replicate a single vector in every row. -/
def repeatRow (x : V) : Rows I V := WithLp.toLp 2 (fun _ ↦ x)

/-- Average the observed rows. -/
noncomputable def sampleMean (x : Rows I V) : V :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i, x i

/-- Linear space of possible stacked means for identically distributed rows. -/
def repeatedMeans (I V : Type*) [Fintype I] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : Submodule ℝ (Rows I V) where
  carrier := {x | ∀ i j, x i = x j}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := by
    intro x y hx hy i j
    simp only [PiLp.add_apply, hx i j, hy i j]
  smul_mem' := by
    intro c x hx i j
    simp only [PiLp.smul_apply, hx i j]

/-- The sufficient projection for identically shifted rows is exactly their
replicated sample mean, including in dimension zero. -/
theorem projection_eq_repeat_mean (x : Rows I V) :
    (repeatedMeans I V).starProjection x = repeatRow (sampleMean x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (fun _ _ ↦ rfl)
  intro w hw
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hconst : ∀ i, w i = w i₀ := fun i ↦ hw i i₀
  have hzero : (∑ i, (x i - sampleMean x)) = 0 := by
    have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [Finset.sum_sub_distrib, sampleMean, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn]
  calc
    _ = ∑ i, ⟪x i - sampleMean x, w i₀⟫ := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      change ⟪x i - sampleMean x, w i⟫ = _
      rw [hconst i]
    _ = 0 := by rw [← sum_inner, hzero, inner_zero_left]

variable [MeasurableSpace V] [BorelSpace V]

omit [Nonempty I] in
/-- In the Hilbert product of the rows, standard Gaussian noise is the law
of independently generated standard Gaussian vectors in every row. -/
theorem iid_rows_stdGaussian :
    (Measure.pi (fun _ : I ↦ stdGaussian V)).map (WithLp.toLp 2) = stdGaussian (Rows I V) := by
  apply Measure.ext_of_charFun
  ext t : 1
  simp_rw [charFun_pi, charFun_stdGaussian, ← Complex.exp_sum, ← Complex.ofReal_pow,
    PiLp.norm_sq_eq_of_L2 _ t]
  simp [Finset.sum_div, neg_div]

/-- Exact Gaussian reconstruction from the replicated mean. The kernel
does not depend on the unknown common location. Its complement noise is
a fresh standard Gaussian sample with its own mean subtracted. -/
theorem restore_sample_mean (θ : V) :
    restoreProjection (repeatedMeans I V) ∘ₘ
      (((stdGaussian (Rows I V)).map (repeatRow θ + ·)).map
        (fun x ↦ repeatRow (sampleMean x))) =
      (stdGaussian (Rows I V)).map (repeatRow θ + ·) := by
  have heq : (fun x : Rows I V ↦ repeatRow (sampleMean x)) = (repeatedMeans I V).starProjection :=
    funext fun x ↦ (projection_eq_repeat_mean x).symm
  rw [heq]
  exact restoreProjection_exact _ _ (fun _ _ ↦ rfl)

end Rows

end ConfidenceBalls.Transfer
