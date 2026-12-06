module

public import ConfidenceBalls.GaussianMeanReduction
public import ConfidenceBalls.GaussianLabelRank
public import ConfidenceBalls.GaussianScalarEscape

/-! Effective covariance when the identity of the reliable auxiliary study
is known. The mean subspace contains the target and the one free bias.
Whitening the residual diagnostic leaves the target coordinate fixed. -/

@[expose] public section

namespace ConfidenceBalls.Revealed

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection MultiFace GaussianMeanReduction

noncomputable section

def retained (i : Fin 2) : Option Unit→Option (Fin 2)
  | none=>none
  | some _=>some i

theorem retained_injective (i : Fin 2) : Function.Injective (retained i) := by
  intro x y h;cases x <;> cases y <;> simp_all [retained]

def insertion (i : Fin 2) := (pick (retained i))ᵀ

def residualCov (G : Full (Fin 2)) (i : Fin 2) := covariance G (insertion i)

theorem subspace_precision {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) :
    (precision G (insertion i)).PosDef := by
  unfold precision insertion;rw [Matrix.transpose_transpose,pick_cov]
  exact hG.inv.submatrix (retained_injective i)

theorem residual_pos {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) :
    (residualCov G i).PosDef:=(subspace_precision hG i).inv

def diagnosticScale (t : ℝ) : Full Unit:=diagonal (fun j=>j.elim 1 (fun _=>t))

theorem scale_transpose (t : ℝ) : (diagnosticScale t)ᵀ=diagnosticScale t := Matrix.diagonal_transpose _

theorem scales_cancel {t : ℝ} (ht : t≠0) : diagnosticScale t*diagnosticScale t⁻¹=1 := by
  rw [diagnosticScale,diagnosticScale,Matrix.diagonal_mul_diagonal]
  ext i j;cases i <;> cases j <;> simp [ht]

theorem scale_inv {t : ℝ} (ht : t≠0) : (diagnosticScale t)⁻¹=diagnosticScale t⁻¹:=
  Matrix.inv_eq_right_inv (scales_cancel ht)

def freeScale (G : Full (Fin 2)) (i : Fin 2) := √(residualCov G i (some ()) (some ()))
def basis (G : Full (Fin 2)) (i : Fin 2) := insertion i*diagnosticScale (freeScale G i)
def reduced (G : Full (Fin 2)) (i : Fin 2) := covariance G (basis G i)

theorem freeScale_pos {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) : 0<freeScale G i:=
  sqrt_pos.mpr (residual_pos hG i).diag_pos

theorem basis_precision (G : Full (Fin 2)) (i : Fin 2) :
    precision G (basis G i)=diagnosticScale (freeScale G i)*precision G (insertion i)*diagnosticScale (freeScale G i) := by
  simp only [precision,basis,Matrix.transpose_mul,scale_transpose,Matrix.mul_assoc]

theorem basis_positive {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) :
    (precision G (basis G i)).PosDef := by
  let D:=diagnosticScale (freeScale G i)
  have he : D*diagnosticScale (freeScale G i)⁻¹=1:=scales_cancel (freeScale_pos hG i).ne'
  have hi : Function.Injective D.vecMul:=Matrix.vecMul_injective_of_isUnit (IsUnit.of_mul_eq_one _ he)
  rw [basis_precision]
  simpa only [D,scale_transpose] using congruence_posDef (subspace_precision hG i) hi

theorem reduced_positive {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) :
    (reduced G i).PosDef:=(basis_positive hG i).inv

theorem reduced_eq {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) :
    reduced G i=diagnosticScale (freeScale G i)⁻¹*residualCov G i*diagnosticScale (freeScale G i)⁻¹ := by
  unfold reduced GaussianMeanReduction.covariance
  rw [basis_precision,Matrix.mul_inv_rev,Matrix.mul_inv_rev,scale_inv (freeScale_pos hG i).ne']
  change _=diagnosticScale (freeScale G i)⁻¹*(precision G (insertion i))⁻¹*diagnosticScale (freeScale G i)⁻¹
  rw [Matrix.mul_assoc]

theorem whitened {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) : MultiFace.diag (reduced G i)=1 := by
  rw [reduced_eq hG i]
  ext j k;cases j;cases k
  change (diagnosticScale (freeScale G i)⁻¹*residualCov G i*diagnosticScale (freeScale G i)⁻¹) (some ()) (some ())=1
  unfold diagnosticScale
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  change ((freeScale G i)⁻¹*residualCov G i (some ()) (some ()))*(freeScale G i)⁻¹=1
  have hh : (freeScale G i)^2=residualCov G i (some ()) (some ()):=sq_sqrt (residual_pos hG i).diag_pos.le
  rw [← hh];field_simp [(freeScale_pos hG i).ne']

theorem trusted_variance {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) :
    reduced G i none none=residualCov G i none none := by
  rw [reduced_eq hG i,diagnosticScale,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp

end
end ConfidenceBalls.Revealed
