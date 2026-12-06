module

public import ConfidenceBalls.TraceQuantileBenchmark
public import ConfidenceBalls.TraceGainSpectral

/-! The displaced Gaussian bound in coordinate-free determinant and inverse
form, with the optimizing scale running over the open spectral domain. -/

@[expose] public section

namespace ConfidenceBalls.TraceQuantile

open Real Matrix TraceGaussian
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem precision_quad (m : Vec ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {h : ℝ}
    (hd : ∀ i, 0<1-2*h*hC.isHermitian.eigenvalues i) :
    ⟪m,mat ((1-(2*h) • C)⁻¹) m⟫=∑ i, (eigenMean m hC i)^2/(1-2*h*hC.isHermitian.eigenvalues i) := by
  let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
  let a := hC.isHermitian.eigenvalues
  let d i := 1-2*h*a i
  have ht : Uᵀ*U=1 := unitary_left hC
  have hur : U*Uᵀ=1 := unitary_right hC
  have hCfac : C=U*diagonal a*Uᵀ := spectral_factor hC
  have hP : 1-(2*h) • C = U*diagonal d*Uᵀ := by
    have hg : diagonal d = (1:Matrix ι ι ℝ)-(2*h) • diagonal a := by
      rw [← diagonal_one,← diagonal_smul,← diagonal_sub]
      rfl
    rw [hg,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hur,Matrix.mul_smul,Matrix.smul_mul,hCfac]
  have hinv : (1-(2*h) • C)⁻¹=U*diagonal (fun i => (d i)⁻¹)*Uᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [hP,show (U*diagonal d*Uᵀ)*(U*diagonal (fun i => (d i)⁻¹)*Uᵀ)=
      U*diagonal d*(Uᵀ*U)*diagonal (fun i => (d i)⁻¹)*Uᵀ by simp only [Matrix.mul_assoc],
      ht,Matrix.mul_one,Matrix.mul_assoc U (diagonal d),diagonal_mul_diagonal,
      show (fun i => d i*(d i)⁻¹)=fun _ => 1 from funext (fun i => mul_inv_cancel₀ (hd i).ne'),
      diagonal_one,Matrix.mul_one,hur]
  conv_lhs => rw [hinv,mat_mul,mat_mul,← transpose_transpose U,← inner_mat]
  rw [inner_mat_comm]
  change (∑ i, mat Uᵀ m i*((diagonal (fun i => (d i)⁻¹)) *ᵥ (mat Uᵀ m)) i) =
    ∑ i, (mat Uᵀ m i)^2/d i
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal,div_eq_mul_inv]
  ring

/-- The basis-free variational expression for the displaced Gaussian
quantile, using the same scale and normalization as the paper. -/
def determinantBound (m : Vec ι) (C : Matrix ι ι ℝ) (L : ℝ) :=
  sInf {y | ∃ s, 2*‖mat C‖<s ∧
    s*(L-log (1-(2/s) • C).det/2)+⟪m,mat ((1-(2/s) • C)⁻¹) m⟫=y}

theorem matrixBound_eq_determinantBound (m : Vec ι) {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (hn : C≠0) (L : ℝ) :
    matrixBound m hC L = determinantBound m C L := by
  let a := hC.isHermitian.eigenvalues
  have hdom {h : ℝ} (hh : admissible a h) : 2*‖mat C‖<1/h := by
    obtain ⟨i,_⟩ := eigenvalue_pos hC hn
    obtain ⟨j,_,hj⟩ := (Finset.univ : Finset ι).exists_max_image a ⟨i,Finset.mem_univ _⟩
    have hb := opNorm_le_of_eigenvalues hC (hC.eigenvalues_nonneg j) (fun k => hj k (Finset.mem_univ _))
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤2))
    exact (lt_div_iff₀ hh.1).mpr (by nlinarith only [hh.2 j])
  have hadm {s : ℝ} (hs : 2*‖mat C‖<s) : admissible a (1/s) := by
    have hsp : 0<s := lt_of_le_of_lt (by positivity) hs
    refine ⟨by positivity,?_⟩
    intro i
    have hlt : 2*a i<s :=
      (mul_le_mul_of_nonneg_left (eigenvalue_le_norm hC i) (by norm_num : (0:ℝ)≤2)).trans_lt hs
    rw [show 2*(1/s)*a i=2*a i/s by ring]
    linarith [(div_lt_one hsp).mpr hlt]
  have hobj {h : ℝ} (hh : admissible a h) :
      (L+Spectral.logMoment a 0 h)/h+∑ i, (eigenMean m hC i)^2/(1-2*h*a i) =
      1/h*(L-log (1-(2/(1/h)) • C).det/2)+⟪m,mat ((1-(2/(1/h)) • C)⁻¹) m⟫ := by
    rw [show 2/(1/h)=2*h by simp [div_eq_mul_inv],precision_quad m hC hh.2,
      show Spectral.logMoment a 0 h= -log (1-(2*h) • C).det/2 from TraceGain.centered_logDet hC hh.2]
    ring
  rw [matrixBound_formula,determinantBound]
  congr 1
  ext y
  constructor
  · rintro ⟨h,hh,hy⟩
    exact ⟨1/h,hdom hh,(hobj hh).symm.trans hy⟩
  · rintro ⟨s,hs,hy⟩
    have hg := hobj (hadm hs)
    rw [one_div_one_div] at hg
    exact ⟨1/s,hadm hs,hg.trans hy⟩

end
end ConfidenceBalls.TraceQuantile
