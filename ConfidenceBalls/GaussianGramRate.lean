module

public import ConfidenceBalls.GaussianRowMixture

/-! Quadratic displacement and variance in a Gaussian row comparison,
expressed as continuous functions of the orientation Gram. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory

noncomputable section

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq ι] [DecidableEq κ]

def factorTrace (G : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (H : Matrix κ κ ℝ) :=
  ((C * G⁻¹ * Cᵀ)*H).trace

def factorVariance (G T : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (H : Matrix κ κ ℝ) :=
  (((C*G⁻¹ᵀ)*T*(C*G⁻¹ᵀ)ᵀ)*H).trace

omit [DecidableEq ι] [DecidableEq κ] in
theorem loss_factor (D : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (x : κ → ℝ) :
    Gram.loss A (D *ᵥ x)=Gram.loss (Dᵀ*A*D) x := by
  unfold Gram.loss
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_comm (D *ᵥ x),← dotProduct_transpose_mulVec]

omit [DecidableEq κ] in
theorem energy_of_factor [Nonempty ρ] (G : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (Z : ρ → κ → ℝ) :
    shiftEnergy G (color Cᵀ Z)=(Fintype.card ρ:ℝ)*factorTrace G C (empirical Z) := by
  have hd : (Fintype.card ρ:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  unfold shiftEnergy factorTrace empirical
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hd,one_mul,trace_scatter]
  simp [color,loss_factor]

omit [DecidableEq κ] in
theorem variance_of_factor [Nonempty ρ] (G T : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (Z : ρ → κ → ℝ) :
    shiftVariance G T (color Cᵀ Z)=(Fintype.card ρ:ℝ)*factorVariance G T C (empirical Z) := by
  have hd : (Fintype.card ρ:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  unfold shiftVariance factorVariance empirical
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hd,one_mul,trace_scatter]
  simp only [color,Matrix.mulVec_mulVec,loss_factor,Matrix.transpose_mul,Matrix.transpose_transpose]

omit [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq κ] in
theorem color_difference (Y A : Matrix κ ι ℝ) (Z : ρ → κ → ℝ) :
    (Matrix.of (color Yᵀ Z))-(Matrix.of (color Aᵀ Z))= Matrix.of (color (Y-A)ᵀ Z) := by
  ext i j
  simp [color,Matrix.sub_mulVec]

omit [DecidableEq κ] in
theorem continuous_factorTrace (G : Matrix ι ι ℝ) :
    Continuous (fun z : Matrix κ ι ℝ × Matrix κ κ ℝ => factorTrace G z.1 z.2) := by
  unfold factorTrace Matrix.trace
  fun_prop

omit [DecidableEq κ] in
theorem continuous_factorVariance (G T : Matrix ι ι ℝ) :
    Continuous (fun z : Matrix κ ι ℝ × Matrix κ κ ℝ => factorVariance G T z.1 z.2) := by
  unfold factorVariance Matrix.trace
  fun_prop

end
end ConfidenceBalls.MultiGaussian
