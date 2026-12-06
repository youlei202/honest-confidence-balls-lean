module

public import ConfidenceBalls.TraceCriterion

/-! The covariance criterion in the original block covariance parameters. -/

@[expose] public section

namespace ConfidenceBalls.TraceCriterion

open MeasureTheory ProbabilityTheory Filter Real Matrix Set TraceExperiment TraceGaussian TraceQuantile
open scoped ENNReal Topology

noncomputable section

/-- The covariance supplied in the original coordinates is admissible
exactly when the Gaussian regression residual is positive semidefinite. -/
theorem admissible_block {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) :
    (Matrix.fromBlocks T K Kᵀ (1 : Matrix κ κ ℝ)).PosSemidef ↔ (T-K*Kᵀ).PosSemidef := by
  let _ : Invertible (1:Matrix κ κ ℝ) := invertibleOne
  simpa only [conjTranspose_eq_transpose_of_trivial,inv_one,Matrix.mul_one] using
    (Matrix.PosDef.fromBlocks₂₂ T K (Matrix.PosDef.one (n := κ) (R := ℝ)))

/-- The same criterion stated directly in terms of the trusted covariance
and the cross-covariance in the observed block Gaussian law. -/
theorem paper_trace_blocks (I J : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
    (T : (n : ℕ) → Matrix (I n) (I n) ℝ) (K : (n : ℕ) → Matrix (I n) (J n) ℝ)
    (hjoint : ∀ n, (Matrix.fromBlocks (T n) (K n) (K n)ᵀ (1 : Matrix (J n) (J n) ℝ)).PosSemidef)
    (hn : ∀ n, T n≠0) (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) :
    let S n := K n*(K n)ᵀ
    let r n := (S n).trace/scale (T n) (L n)
    let w n := (width (T n-S n) (K n) (L n)).toReal/normQuantile 0 (T n) (L n)
    (limsup w atTop<1 ↔ 0<liminf r atTop) ∧
      (Tendsto r atTop (𝓝 0) → Tendsto w atTop (𝓝 1)) := by
  have H := paper_trace I J (fun n => T n-K n*(K n)ᵀ) K
    (fun n => (admissible_block (T n) (K n)).mp (hjoint n))
    (fun n => by rw [sub_add_cancel];exact hn n) L hL
  simpa only [sub_add_cancel] using H

end
end ConfidenceBalls.TraceCriterion
