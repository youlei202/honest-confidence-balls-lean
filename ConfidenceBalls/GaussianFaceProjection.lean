module

public import ConfidenceBalls.GaussianOrbitBasis

/-! The minimum cost of a zero-mean constraint on linear contrasts.
The displayed correction attains the marginal Mahalanobis penalty, even
when the means on every complementary contrast are unrestricted. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory

noncomputable section

variable {ι κ η ρ : Type*} [Fintype ι] [Fintype κ] [Fintype η] [Fintype ρ]
  [DecidableEq ι] [DecidableEq κ]

def faceCorrection (G : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (Q : Matrix η κ ℝ) :=
  Q*(A*G*Aᵀ)⁻¹*A*G

omit [Fintype η] [DecidableEq ι] in
theorem faceCorrection_contrast (G : Matrix ι ι ℝ) (A : Matrix κ ι ℝ)
    (hH : (A*G*Aᵀ).PosDef) (Q : Matrix η κ ℝ) : faceCorrection G A Q*Aᵀ=Q := by
  let H := A*G*Aᵀ
  calc
    _ = Q*(H⁻¹*H) := by simp [faceCorrection,H,Matrix.mul_assoc]
    _ = Q := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),Matrix.mul_one]

theorem faceCorrection_cost {G : Matrix ι ι ℝ} (hG : G.PosDef) (A : Matrix κ ι ℝ)
    (hH : (A*G*Aᵀ).PosDef) (Q : Matrix η κ ℝ) [DecidableEq η] :
    factorTrace G (faceCorrection G A Q) 1=((A*G*Aᵀ)⁻¹*(Qᵀ*Q)).trace := by
  let C := faceCorrection G A Q
  let H := A*G*Aᵀ
  have he : C*G⁻¹=Q*H⁻¹*A := Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  have ha : A*Cᵀ=Qᵀ := by
    simpa [C] using congrArg Matrix.transpose (faceCorrection_contrast G A hH Q)
  change ((C*G⁻¹*Cᵀ)*1).trace=(H⁻¹*(Qᵀ*Q)).trace
  rw [Matrix.mul_one,he,Matrix.mul_assoc (Q*H⁻¹),ha,Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem empirical_eq_forces_contrast [Nonempty ρ] (A : Matrix κ ι ℝ) (Z : Matrix ρ ι ℝ)
    (M : Matrix η ι ℝ) (hM : M*Aᵀ=0) (hZ : empirical Z=Mᵀ*M) : Z*Aᵀ=0 := by
  have hb : empirical (color A Z)=0 := by
    rw [empirical_contrast A Z,hZ,Matrix.mul_assoc,Matrix.mul_assoc,hM,Matrix.mul_zero,Matrix.mul_zero]
  let X := color A Z
  have hh (i : κ) : ∑ r : ρ,(X r i)^2=0 := by
    have hi := congrFun (congrFun hb i) i
    change (Fintype.card ρ:ℝ)⁻¹ * scatter X i i=0 at hi
    have hd : (Fintype.card ρ:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    simpa [scatter_entry,← sq] using (mul_eq_zero.mp hi).resolve_left (inv_ne_zero hd)
  change Matrix.of (fun r => Z r)*Aᵀ=0
  rw [← color_matrix A (fun r => Z r)]
  ext r i
  have hle := Finset.single_le_sum (f := fun s : ρ => (X s i)^2) (fun s _ => sq_nonneg _) (Finset.mem_univ r)
  rw [hh] at hle
  change X r i=0
  nlinarith [sq_nonneg (X r i)]

end
end ConfidenceBalls.MultiGaussian
