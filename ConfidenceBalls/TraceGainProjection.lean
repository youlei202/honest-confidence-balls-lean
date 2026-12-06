module

public import ConfidenceBalls.TraceGainMoment
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A diagnostic orthogonal projection which removes a prescribed set of
target coordinates. Its trace loss is at most the number of removed
coordinates for every regression contraction. -/

@[expose] public section

namespace ConfidenceBalls.TraceGain

open Set Real Matrix TraceGaussian
open scoped RealInnerProductSpace Matrix

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private def frame (W : Submodule ℝ (E κ)) :
    Matrix κ (Fin (Module.finrank ℝ W)) ℝ :=
  fun i j => ((stdOrthonormalBasis ℝ W j : W) : E κ) i

omit [DecidableEq κ] in
private theorem frame_orthonormal (W : Submodule ℝ (E κ)) : (frame W)ᵀ*frame W=1 := by
  let b := stdOrthonormalBasis ℝ W
  ext i j
  calc
    _ = ⟪b j,b i⟫ := by
      change ∑ k, _ * _ = ⟪((b j : W) : E κ),((b i : W) : E κ)⟫
      rfl
    _ = _ := by rw [b.inner_eq_ite, Matrix.one_apply]; split_ifs <;> simp_all

omit [DecidableEq κ] in
private theorem frame_reconstruct (W : Submodule ℝ (E κ)) (x : W) :
    mat (frame W) ((stdOrthonormalBasis ℝ W).repr x) = (x : E κ) := by
  let b := stdOrthonormalBasis ℝ W
  ext i
  have hc := congrArg (fun z : W => (z : E κ) i) (b.sum_repr x)
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,
    smul_eq_mul] at hc
  change (∑ j, ((b j : W) : E κ) i * b.repr x j) = _
  simpa only [mul_comm] using hc

private theorem frame_extract (W : Submodule ℝ (E κ)) (x : W) :
    mat (frame W)ᵀ (x : E κ) = (stdOrthonormalBasis ℝ W).repr x := by
  let b := stdOrthonormalBasis ℝ W
  ext i
  change (∑j, ((b i : W) : E κ) j * (x : E κ) j) = b.repr x i
  rw [b.repr_apply_apply,real_inner_comm]
  rfl

omit [DecidableEq ι] in
theorem mat_sub (A B : Matrix ι κ ℝ) (x : E κ) : mat (A-B) x=mat A x-mat B x := by
  simp [mat_apply,sub_mulVec]

omit [DecidableEq ι] in
theorem mat_smul (t : ℝ) (A : Matrix ι κ ℝ) (x : E κ) : mat (t • A) x=t • mat A x := by
  simp [mat_apply,smul_mulVec]

/-- Every orthogonal projection is contractive, including rank zero. -/
theorem projection_contract (Q : Matrix κ κ ℝ) (hT : Qᵀ=Q) (hP : Q*Q=Q) (x : E κ) :
    ‖mat Q x‖ ≤ ‖x‖ := by
  have hi : ‖mat Q x‖^2=⟪x,mat Q x⟫ := by
    rw [← real_inner_self_eq_norm_sq,inner_mat,← mat_mul,hT,hP]
  have hb := real_inner_le_norm x (mat Q x)
  nlinarith [norm_nonneg (mat Q x),norm_nonneg x,sq_nonneg (‖x‖-‖mat Q x‖)]

/-- Remove the span of the adjoint images of the indicated target rows.
The regression covariance loses at most the squared operator bound per removed row. -/
theorem prune_rows_scaled (U : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (s : Finset ι)
    {t : ℝ} (hK : ∀ x, ‖mat K x‖≤t*‖x‖) :
    ∃ Q : Matrix κ κ ℝ, Qᵀ=Q ∧ Q*Q=Q ∧
      (∀ (x : E κ) i, i ∈ s → mat Uᵀ (mat (K*Q) x) i=0) ∧
      (K*Kᵀ).trace-t^2*(s.card : ℝ)≤((K*Q)*(K*Q)ᵀ).trace := by
  classical
  let row (i : ι) := WithLp.toLp 2 ((Uᵀ*K) i)
  let W := Submodule.span ℝ (range (fun i : ↥s => row i))
  have hd : Module.finrank ℝ W ≤ s.card := by
    change (range (fun i : ↥s => row i)).finrank ℝ ≤ _
    simpa only [Fintype.card_coe] using finrank_range_le_card (R := ℝ) (fun i : ↥s => row i)
  let F := frame W
  let Q : Matrix κ κ ℝ := 1-F*Fᵀ
  have hF : Fᵀ*F=1 := frame_orthonormal W
  have hT : Qᵀ=Q := by simp [Q,transpose_sub,transpose_mul]
  have hmul : (F*Fᵀ)*(F*Fᵀ)=F*Fᵀ := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Fᵀ,hF,Matrix.one_mul]
  have hP : Q*Q=Q := by
    simp [Q,sub_mul,mul_sub,hmul]
  have hkill (i : ι) (his : i∈s) : mat Q (row i)=0 := by
    have hi : row i ∈ W := Submodule.subset_span (mem_range_self (⟨i,his⟩ : ↥s))
    let x : W := ⟨row i,hi⟩
    change mat Q (x : E κ)=0
    rw [show Q=1-F*Fᵀ from rfl,mat_sub,mat_one,mat_mul,frame_extract W x,frame_reconstruct W x,sub_self]
  refine ⟨Q,hT,hP,?_,?_⟩
  · intro x i hi
    have hr : mat Uᵀ (mat (K*Q) x) i = ⟪mat Q x,row i⟫ := by
      rw [mat_mul,← mat_mul]
      change (∑ j, (Uᵀ*K) i j*mat Q x j) = _
      rfl
    rw [hr,inner_mat,hT,hkill i hi,inner_zero_right]
  · have hcov : (K*Q)*(K*Q)ᵀ + (K*F)*(K*F)ᵀ=K*Kᵀ := by
      simp only [transpose_mul,hT,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q,hP,← Matrix.mul_assoc F,← Matrix.mul_add,← Matrix.add_mul]
      simp [Q]
    have htrace : ((K*F)*(K*F)ᵀ).trace ≤ t^2*(Module.finrank ℝ W : ℝ) := by
      rw [Spectral.removable_trace,Finset.sum_comm]
      calc
        _ = ∑ j : Fin (Module.finrank ℝ W), ‖mat K ((stdOrthonormalBasis ℝ W j : W) : E κ)‖^2 := by
          simp [EuclideanSpace.real_norm_sq_eq,mat_apply,Matrix.mul_apply,Matrix.mulVec,
            dotProduct,F,frame]
        _ ≤ ∑ _j : Fin (Module.finrank ℝ W), t^2 := by
          apply Finset.sum_le_sum
          intro j _
          have hj := hK ((stdOrthonormalBasis ℝ W j : W) : E κ)
          change ‖mat K ((stdOrthonormalBasis ℝ W j : W) : E κ)‖ ≤ t*‖stdOrthonormalBasis ℝ W j‖ at hj
          rw [(stdOrthonormalBasis ℝ W).orthonormal.norm_eq_one,mul_one] at hj
          exact pow_le_pow_left₀ (norm_nonneg _) hj 2
        _ = _ := by simp [mul_comm]
    rw [← hcov,Matrix.trace_add]
    linarith [mul_le_mul_of_nonneg_left (show (Module.finrank ℝ W : ℝ)≤s.card by exact_mod_cast hd) (sq_nonneg t)]

theorem prune_rows (U : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (s : Finset ι)
    (hK : ∀ x, ‖mat K x‖≤‖x‖) :
    ∃ Q : Matrix κ κ ℝ, Qᵀ=Q ∧ Q*Q=Q ∧
      (∀ (x : E κ) i, i ∈ s → mat Uᵀ (mat (K*Q) x) i=0) ∧
      (K*Kᵀ).trace-(s.card : ℝ)≤((K*Q)*(K*Q)ᵀ).trace := by
  simpa only [one_pow,one_mul] using prune_rows_scaled U K s (t := 1) (by simpa only [one_mul] using hK)

omit [DecidableEq ι] in
theorem mat_add (A B : Matrix ι κ ℝ) (x : E κ) : mat (A+B) x=mat A x+mat B x := by
  simp [mat_apply,add_mulVec]

omit [Fintype ι] [DecidableEq ι] in
theorem gram_nonneg (K : Matrix ι κ ℝ) : (K*Kᵀ).PosSemidef := by
  simpa using cov_image K (Matrix.PosSemidef.one : (1 : Matrix κ κ ℝ).PosSemidef)

theorem gram_normSq (K : Matrix ι κ ℝ) (y : E ι) :
    ⟪y,mat (K*Kᵀ) y⟫=‖mat Kᵀ y‖^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_mat,transpose_transpose,mat_mul]

private theorem sqrt_bound {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (hs : u^2≤v^2) : u≤v :=
  (sq_le_sq₀ hu hv).mp hs

theorem regression_transpose {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ) (y : E ι) :
    ‖mat Kᵀ y‖≤√‖mat (C+K*Kᵀ)‖*‖y‖ := by
  have hc : 0≤⟪y,mat C y⟫ := by
    rw [inner_mat_comm]; simpa only [star_trivial] using hC.dotProduct_mulVec_nonneg y
  have hu := (real_inner_le_norm y (mat (C+K*Kᵀ) y)).trans
    (mul_le_mul_of_nonneg_left ((mat (C+K*Kᵀ)).le_opNorm y) (norm_nonneg y))
  rw [mat_add,inner_add_right,gram_normSq] at hu
  apply sqrt_bound (norm_nonneg _) (by positivity)
  rw [mul_pow,sq_sqrt (norm_nonneg _)]
  linarith

theorem regression_bound {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ) (x : E κ) :
    ‖mat K x‖≤√‖mat (C+K*Kᵀ)‖*‖x‖ := by
  by_cases hn : ‖mat K x‖=0
  · rw [hn]; positivity
  have hi := (real_inner_le_norm x (mat Kᵀ (mat K x))).trans
    (mul_le_mul_of_nonneg_left (regression_transpose hC K (mat K x)) (norm_nonneg x))
  rw [← inner_mat,real_inner_self_eq_norm_sq,sq] at hi
  apply le_of_mul_le_mul_right (b := ‖mat K x‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))
  linarith

end
end ConfidenceBalls.TraceGain
