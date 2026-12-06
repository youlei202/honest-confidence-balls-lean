module

public import ConfidenceBalls.TraceGainPrune

/-! A partially regressed center and a projected diagnostic in the actual
Gaussian experiment. Dependence between their two norms is allowed. -/

@[expose] public section

namespace ConfidenceBalls.TraceGain

open Set Real Matrix TraceGaussian TraceQuantile TraceExperiment TraceEnvelope MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Matrix

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem center_covariance (C : Matrix ι ι ℝ) (K : Matrix ι κ ℝ)
    {Q : Matrix κ κ ℝ} (hT : Qᵀ=Q) (hP : Q*Q=Q) (e : ℝ) :
    let F := K*Q
    let B := K-e • F
    (C+B*Bᵀ)+(2*e-e^2) • (F*Fᵀ) = C+K*Kᵀ := by
  let F := K*Q
  have hk : F*Fᵀ = F*Kᵀ := by
    change (K*Q)*(K*Q)ᵀ=(K*Q)*Kᵀ
    rw [transpose_mul,hT,Matrix.mul_assoc,← Matrix.mul_assoc Q,hP,Matrix.mul_assoc]
  have hk' : K*Fᵀ=F*Fᵀ := by rw [hk]; change K*(K*Q)ᵀ=(K*Q)*Kᵀ;rw [transpose_mul,hT,Matrix.mul_assoc]
  change (C+(K-e • F)*(K-e • F)ᵀ)+(2*e-e^2) • (F*Fᵀ)=_
  rw [transpose_sub,transpose_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,hk',← hk]
  module

theorem center_law {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K F : Matrix ι κ ℝ) (e : ℝ) (θ : E ι) (b : E κ) :
    let B := K-e • F
    MeasurePreserving (fun z : E ι × E κ => z.1+mat B z.2-θ) (canonical C K (θ,b))
      (multivariateGaussian (-(e • mat F b)) (C+B*Bᵀ)) := by
  let B := K-e • F
  have hi := ((MeasurePreserving.id (multivariateGaussian (θ-mat K b) C)).prod (unit_linear_image B b))
  have hs := (independent_sum (θ-mat K b) (mat B b) hC (gram_nonneg B)).comp hi
  have ht := (translate ((θ-mat K b)+mat B b) (-θ) (C+B*Bᵀ)).comp hs
  have he : -θ+((θ-mat K b)+mat B b)=-(e • mat F b) := by
    rw [show B=K-e • F from rfl,mat_sub,mat_smul]; abel
  rw [he] at ht
  convert ht using 1
  · funext z; change z.1+mat B z.2-θ = -θ+(z.1+mat B z.2); abel
  · rfl

theorem diagnostic_law (C : Matrix ι ι ℝ) (K F : Matrix ι κ ℝ) (θ : E ι) (b : E κ) :
    MeasurePreserving (fun z : E ι × E κ => mat F z.2) (canonical C K (θ,b))
      (multivariateGaussian (mat F b) (F*Fᵀ)) :=
  (unit_linear_image F b).comp
    (measurePreserving_snd (μ := multivariateGaussian (θ-mat K b) C) (ν := multivariateGaussian b 1))

omit [DecidableEq ι] in
theorem chernoff_of_moment (μ : Measure (E ι)) {h k r x : ℝ} (hh : 0<h)
    (hb : moment μ h ≤ ENNReal.ofReal (exp k)) (hr : k+x≤h*r) :
    μ {y | r<‖y‖^2} ≤ ENNReal.ofReal (exp (-x)) := by
  let f (y : E ι) := ENNReal.ofReal (exp (h*‖y‖^2))
  let t := ENNReal.ofReal (exp (h*r))
  have ht : t≠0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hp := mul_meas_ge_le_lintegral (μ := μ) hf t
  have hm : μ {y | r<‖y‖^2} ≤ μ {y | t≤f y} :=
    measure_mono (fun _ hy => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hy) hh.le)))
  apply (ENNReal.mul_le_mul_iff_right ht ENNReal.ofReal_ne_top).mp
  calc
    _ ≤ t*μ {y | t≤f y} := mul_le_mul_right hm _
    _ ≤ moment μ h := hp
    _ ≤ ENNReal.ofReal (exp k) := hb
    _ ≤ t*ENNReal.ofReal (exp (-x)) := by
      dsimp [t]
      rw [← ENNReal.ofReal_mul (exp_nonneg _),← exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply exp_le_exp.mpr
      linarith

end
end ConfidenceBalls.TraceGain
