module

public import ConfidenceBalls.TraceQuantileDensity
public import ConfidenceBalls.TraceGaussianModel
public import ConfidenceBalls.GaussianPower

/-! The nominal diagnostic Gaussian is dominated by a Gaussian with inflated
coordinate variances. The log cost is at most half the trace increment. -/

@[expose] public section

namespace ConfidenceBalls.TraceExperiment

open MeasureTheory ProbabilityTheory Set Real Matrix TraceGaussian TraceQuantile
open scoped ENNReal NNReal

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem diagonal_coordinates (v : ι → ℝ≥0) :
    MeasurePreserving (WithLp.toLp 2) (diagLaw 0 v)
      (multivariateGaussian 0 (diagonal (fun i => (v i:ℝ)))) := by
  let a := fun i => √(v i)
  let f (z : ι → ℝ) (i : ι) := a i*z i
  have hf : MeasurePreserving f (diagLaw 0 1) (diagLaw 0 v) := by
    refine measurePreserving_pi _ _ (f := fun i z => a i*z) ?_
    intro i
    refine ⟨by fun_prop,?_⟩
    rw [gaussianReal_map_const_mul]
    simp [a]
  have h0 : MeasurePreserving (WithLp.toLp 2) (diagLaw (0:ι→ℝ) 1) (multivariateGaussian 0 (1:Matrix ι ι ℝ)) := by
    rw [multivariateGaussian_zero_one]
    exact ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have he := (unit_linear_image (diagonal a) 0).comp h0
  have ha : diagonal a*(diagonal a)ᵀ=diagonal (fun i => (v i:ℝ)) := by
    rw [diagonal_transpose,diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_self_sqrt (v i).2
  rw [map_zero,ha] at he
  refine ⟨by fun_prop,?_⟩
  rw [← hf.map_eq,Measure.map_map (by fun_prop) hf.measurable,← he.map_eq]
  congr 1
  funext z
  apply PiLp.ext
  intro i
  exact (diag_action a _ i).symm

private theorem density_envelope {v : ℝ≥0} (hv : (1:ℝ)≤v) (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ exp (((v:ℝ)-1)/2)*gaussianPDFReal 0 v x := by
  have hv' : (0:ℝ)<v := zero_lt_one.trans_le hv
  rw [GaussianPower.density_ratio 0 x (by exact_mod_cast hv' : 0<v),← mul_assoc,← exp_add]
  apply le_mul_of_one_le_left (gaussianPDFReal_nonneg _ _ _)
  apply one_le_exp
  unfold GaussianPower.score
  rw [sub_zero]
  have hfrac : x^2/(2*(v:ℝ))≤x^2/2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
  linarith [log_le_sub_one_of_pos hv']

omit [DecidableEq ι] in
theorem diagonal_domination (v : ι → ℝ≥0) (hv : ∀ i, 1≤v i) (f : (ι → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ y, f y ∂diagLaw 0 1 ≤ ENNReal.ofReal (exp ((∑ i, ((v i:ℝ)-1))/2)) *
      ∫⁻ y, f y ∂diagLaw 0 v := by
  let c := exp ((∑ i, ((v i:ℝ)-1))/2)
  have hc : 0≤c := (exp_pos _).le
  have hp (y : ι → ℝ) : diagDensity 0 1 y ≤ c*diagDensity 0 v y := by
    dsimp [c,diagDensity]
    rw [Finset.sum_div,exp_sum,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun i _ => gaussianPDFReal_nonneg _ _ _)
    intro i _
    exact density_envelope (by exact_mod_cast hv i) _
  have hn i : v i≠0 := (zero_lt_one.trans_le (hv i)).ne'
  rw [← diag_density (0:ι→ℝ) (v := 1) (fun _ => one_ne_zero),
    ← diag_density 0 hn,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ (show Measurable (fun y => ENNReal.ofReal (diagDensity 0 v y)*f y) by fun_prop)]
  apply lintegral_mono
  intro y
  change ENNReal.ofReal (diagDensity 0 1 y)*f y ≤ ENNReal.ofReal c*(ENNReal.ofReal (diagDensity 0 v y)*f y)
  rw [← mul_assoc,← ENNReal.ofReal_mul hc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hp y)) _

theorem diagnostic_domination (v : ι → ℝ≥0) (hv : ∀ i, 1≤v i) (f : E ι → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ y, f y ∂multivariateGaussian 0 (1:Matrix ι ι ℝ) ≤
      ENNReal.ofReal (exp ((∑ i, ((v i:ℝ)-1))/2)) *
      ∫⁻ y, f y ∂multivariateGaussian 0 (diagonal (fun i => (v i:ℝ))) := by
  have h1 := (diagonal_coordinates (1:ι → ℝ≥0)).map_eq
  simp only [Pi.one_apply,NNReal.coe_one,diagonal_one] at h1
  rw [← h1,← (diagonal_coordinates v).map_eq,lintegral_map hf (by fun_prop),lintegral_map hf (by fun_prop)]
  exact diagonal_domination v hv _ (hf.comp (by fun_prop))

end
end ConfidenceBalls.TraceExperiment
