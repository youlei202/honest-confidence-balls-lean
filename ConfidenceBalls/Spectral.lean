module

public import ConfidenceBalls.GaussianNorm
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Quadratic Gaussian tails for arbitrary spectra and the trace removed
by a whitened diagnostic. Zero-variance directions can add a deterministic
squared displacement `b` in the probability bound. -/

@[expose] public section

namespace ConfidenceBalls.Spectral

open Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

noncomputable section

variable {ι : Type*} [Fintype ι]

def squared (variances m : ι → ℝ) : ℝ := ∑ i, variances i*(m i)^2

/-- Per-coordinate log moment for variance λ and standardized displacement m. -/
def logMoment (variances m : ι → ℝ) (h : ℝ) : ℝ :=
  ∑ i, (-log (1-2*h*variances i)/2 + (1/(1-2*h*variances i)-1)*(m i)^2/2)

theorem moment (variances m : ι → ℝ) {h : ℝ} (hh : ∀ i, 0 < 1-2*h*variances i) :
    ∫ x, exp (h*squared variances x) ∂GaussianNorm.law m = exp (logMoment variances m h) := by
  unfold squared GaussianNorm.law logMoment
  simp_rw [Finset.mul_sum, exp_sum]
  have hfun (i : ι) (x : ℝ) : exp (h*(variances i*x^2)) = exp ((h*variances i)*x^2) := by rw [mul_assoc]
  simp_rw [hfun]
  rw [integral_fintype_prod_eq_prod (f := fun i x => exp (h*variances i*x^2))]
  apply Finset.prod_congr rfl
  intro i _
  let v : ℝ≥0 := ⟨(1-2*h*variances i)⁻¹,(inv_pos.mpr (hh i)).le⟩
  have hv : 0 < v := by exact_mod_cast inv_pos.mpr (hh i)
  have he : Radial.optimalTilt v = h*variances i := by
    change (1-((1-2*h*variances i)⁻¹)⁻¹)/2 = _
    rw [inv_inv]
    ring
  rw [← he, GaussianNorm.integral_exp_sq (m i) hv]
  change exp (log (1-2*h*variances i)⁻¹ / 2 + ((1-2*h*variances i)⁻¹-1)*(m i)^2/2) = _
  rw [log_inv, one_div]

/-- Every admissible tilt gives a coverage bound on the same squared radius
that is minimized in the supplementary Gaussian quantile lemma. -/
theorem chernoff (variances m : ι → ℝ) (b L : ℝ) {s : ℝ} (hs : 0 < s)
    (hdom : ∀ i, 2*variances i < s) :
    (GaussianNorm.law m).real {x | b+s*(L+logMoment variances m (1/s)) ≤ b+squared variances x}
      ≤ exp (-L) := by
  let h := 1/s
  let ψ := logMoment variances m h
  have hh : 0 < h := by dsimp [h]; positivity
  have hd (i : ι) : 0 < 1-2*h*variances i := by
    have := (div_lt_one hs).mpr (hdom i)
    change 0 < 1-2*(1/s)*variances i
    rw [show 2*(1/s)*variances i = 2*variances i/s by ring]
    linarith
  have hm := moment variances m hd
  have hf : Integrable (fun x => exp (h*squared variances x)) (GaussianNorm.law m) := by
    by_contra hn
    rw [integral_undef hn] at hm
    exact (exp_pos _).ne' hm.symm
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (μ := GaussianNorm.law m) (f := fun x => exp (h*squared variances x))
    (ae_of_all _ fun _ => (exp_pos _).le) hf (exp (L+ψ))
  rw [hm] at hmk
  have he : h*(s*(L+ψ))=L+ψ := by dsimp [h]; field_simp
  have hhset : {x : ι → ℝ | b+s*(L+ψ) ≤ b+squared variances x} ⊆
      {x | exp (L+ψ) ≤ exp (h*squared variances x)} := by
    intro x hx
    apply exp_le_exp.mpr
    rw [← he]
    exact mul_le_mul_of_nonneg_left (le_of_add_le_add_left hx) hh.le
  calc
    _ ≤ _ := measureReal_mono hhset
    _ ≤ exp ψ / exp (L+ψ) := (le_div_iff₀ (exp_pos _)).mpr (by simpa [mul_comm] using hmk)
    _ = _ := by rw [← exp_sub]; congr 1; ring

variable {κ : Type*} [Fintype κ]

/-- Trace of the positive semidefinite regression covariance KKᵀ, in any
pair of coordinate bases. -/
theorem removable_trace (K : Matrix ι κ ℝ) :
    (K*K.transpose).trace = ∑ i, ∑ j, (K i j)^2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem removable_trace_nonneg (K : Matrix ι κ ℝ) : 0 ≤ (K*K.transpose).trace := by
  rw [removable_trace]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem residual_trace {cov : Matrix ι ι ℝ} {K : Matrix ι κ ℝ} (hc : (cov-K*K.transpose).PosSemidef) :
    0 ≤ (K*K.transpose).trace ∧ (K*K.transpose).trace ≤ cov.trace := by
  have h := hc.trace_nonneg
  rw [Matrix.trace_sub] at h
  exact ⟨removable_trace_nonneg K, sub_nonneg.mp h⟩

end
end ConfidenceBalls.Spectral
