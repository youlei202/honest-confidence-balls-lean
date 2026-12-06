module

public import ConfidenceBalls.ContactWindowPriorOpt
public import ConfidenceBalls.GaussianAnchorEquality

/-! Strictness in Gaussian data processing. A full Gram spending no more
than its diagnostic rate is forced to have the original conditional law
under the optimally inflated one-column covariance. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MultiGaussian MultiFace TraceGaussian
open scoped Matrix Topology MatrixOrder

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
private theorem variance_detects {G T : Matrix ι ι ℝ} (hG : G.IsHermitian) (hT : T.IsHermitian) (hne : G≠T) :
    ∃x : ι→ℝ,Gram.loss G x≠Gram.loss T x := by
  by_contra! h
  have order {X Y : Matrix ι ι ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
      (he : ∀u : ι→ℝ,Gram.loss X u=Gram.loss Y u) : X≤Y := by
    apply sub_nonneg.mp
    apply Matrix.PosSemidef.nonneg
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨hY.sub hX,?_⟩
    intro u;rw [star_trivial,Matrix.sub_mulVec,dotProduct_sub]
    change 0≤Gram.loss Y u-Gram.loss X u
    rw [he,sub_self]
  exact hne (le_antisymm (order hG hT h) (order hT hG fun x=>(h x).symm))

omit [DecidableEq ι] in
private theorem scalar_contrast (S : Matrix ι ι ℝ) (x : ι→ℝ) :
    replicateRow Unit x*S*(replicateRow Unit x)ᵀ=scalar (Gram.loss S x) := by
  ext i j;cases i;cases j
  change (∑k,(∑l,x l*S l k)*x k)=∑l,x l*∑k,S l k*x k
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

private theorem positive_scalar_divergence {x y : ℝ} (hx : 0<x) (hy : 0<y) (hne : x≠y) :
    0<divergence (scalar x) (scalar y) := by
  have ni : y/x≠1:= fun h=>hne ((div_eq_one_iff_eq hx.ne').mp h).symm
  have hh:=log_lt_sub_one_of_pos (div_pos hy hx) ni
  rw [log_div hy.ne' hx.ne'] at hh
  have hin : (scalar x)⁻¹=scalar x⁻¹:=by
    apply Matrix.inv_eq_right_inv;ext i j;cases i;cases j;simp [Matrix.mul_apply,MultiGaussian.scalar,hx.ne']
  have tr : (scalar x⁻¹*scalar y).trace=y/x := by simp [Matrix.trace,Matrix.mul_apply,MultiGaussian.scalar,div_eq_inv_mul]
  have det (a : ℝ) : (scalar a).det=a:=by rw [Matrix.det_eq_elem_of_subsingleton _ ()];rfl
  rw [divergence,hin,tr,det,det];simp only [Fintype.card_unique,Nat.cast_one];linarith

theorem divergence_pos_of_ne {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) (hne : G≠T) : 0<divergence G T := by
  obtain ⟨x,hx⟩:=variance_detects hG.isHermitian hT.isHermitian hne
  have hn : x≠0:=by rintro rfl;simp [Gram.loss] at hx
  have inj : Function.Injective (replicateRow Unit x).vecMul := by
    obtain ⟨j,hj⟩:=Function.ne_iff.mp hn
    intro a b hab;have hh:=congrFun hab j
    change (∑r : Unit,a r*x j)=∑r : Unit,b r*x j at hh
    rw [Fintype.sum_unique,Fintype.sum_unique] at hh
    funext k;cases k;exact mul_right_cancel₀ hj hh
  have h:=divergence_contrast hG hT (replicateRow Unit x) inj
  rw [scalar_contrast,scalar_contrast] at h
  exact (positive_scalar_divergence (Gram.loss_pos hG hn) (Gram.loss_pos hT hn) hx).trans_le h

private theorem strict_divergence_mid {T S : Matrix ι ι ℝ} (hT : T.PosDef) (hS : S.PosDef) (hne : T≠S) (G : Matrix ι ι ℝ) :
    let a:=(1/2:ℝ)
    divergence G (a • T+a • S)<a*divergence G T+a*divergence G S := by
  let a:=(1/2:ℝ)
  let M:=a • T+a • S
  have hM : M.PosDef:=mix_posdef hT hS (by norm_num : 0≤(1/2:ℝ)) (by norm_num) (by norm_num)
  have heim : M≠T := by
    intro h;apply hne
    have hu:=congrArg (fun X : Matrix ι ι ℝ=>(2:ℝ) • X) h
    change (2:ℝ) • (a • T+a • S)= (2:ℝ) • T at hu
    rw [smul_add,smul_smul,smul_smul,show (2:ℝ)*a=1 by norm_num [a],one_smul,one_smul] at hu
    rw [show (2:ℝ) • T=T+T by module] at hu
    exact (add_left_cancel hu).symm
  have hf (X : Matrix ι ι ℝ) : divergence G X-score G M X=divergence M X := by
    unfold score divergence;simp only [Matrix.sub_mul,Matrix.trace_sub];ring
  have hs:=divergence_nonneg hM hS
  have ht:=divergence_pos_of_ne hM hT heim
  have hl:=score_affine G M T S (show a+a=1 by norm_num [a])
  change divergence G M<a*divergence G T+a*divergence G S
  rw [←score_self hM,hl]
  rw [←hf] at hs ht
  dsimp only [a];linarith

theorem unique_central_extension {G R S : Matrix ι ι ℝ} (hG : G.PosDef) (hR : R.PosDef) (hS : S.PosDef)
    (P : Matrix κ ι ℝ) (hp : Function.Injective P.vecMul) (hd : P*R*Pᵀ=P*S*Pᵀ)
    (hr : divergence G R≤divergence (P*G*Pᵀ) (P*R*Pᵀ))
    (hs : divergence G S≤divergence (P*G*Pᵀ) (P*R*Pᵀ)) : R=S := by
  by_contra hne
  let a:=(1/2:ℝ)
  let M:=a • R+a • S
  have hM : M.PosDef:=mix_posdef hR hS (by norm_num : 0≤(1/2:ℝ)) (by norm_num) (by norm_num)
  have hm : P*M*Pᵀ=P*R*Pᵀ := by
    simp only [M,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,←hd,←add_smul,show a+a=1 by norm_num [a],one_smul]
  have hh:=divergence_contrast hG hM P hp
  rw [hm] at hh
  have ht:=strict_divergence_mid hR hS hne G
  change divergence G M<(1/2:ℝ)*divergence G R+(1/2:ℝ)*divergence G S at ht
  linarith

end
end ConfidenceBalls.Contact
