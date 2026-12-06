module

public import ConfidenceBalls.ContactPlateauInterval
public import ConfidenceBalls.GaussianLabelInterpolation

/-! Convex interpolation on the two Gaussian faces keeps a common
diagnostic and makes the mixed loss concave for each fixed weight. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set
open scoped Matrix Topology

noncomputable section

def blend {X : Type*} [SMul ℝ X] [Add X] (t : ℝ) (x y : X) := (1-t) • x+t • y

def Fits (f : Bool) (B : ℝ) (S V : M3) : Prop :=
  closedFace true S ∧ closedFace false V ∧ diagnostic S=diagnostic V ∧ allowed f (diagnostic S) B

theorem blend_face {f : Bool} {S V : M3} (hs : closedFace f S) (hv : closedFace f V) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    closedFace f (blend t S V) := by
  rw [as_joint] at hs hv ⊢
  have H := MultiFace.joint_mix_cost ![0,label f] G zero_lt_one hs hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simpa only [mul_one,sub_add_cancel,blend] using H

theorem blend_fits {f : Bool} {B C : ℝ} {S T V W : M3} (h : Fits f B S T) (h' : Fits f C V W)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : Fits f ((1-t)*B+t*C) (blend t S V) (blend t T W) := by
  obtain ⟨hs,ht',he,hh⟩ := h
  obtain ⟨hv,hw,he',hh'⟩ := h'
  have hdiag (X Y : M3) : diagnostic (blend t X Y)=blend t (diagnostic X) (diagnostic Y) := rfl
  refine ⟨blend_face hs hv ht,blend_face ht' hw ht,by rw [hdiag,hdiag,he,he'],?_⟩
  intro U
  have H := hh U
  have K := hh' U
  have eqn : Diagnostic.plane U.val (symOf (diagnostic (blend t S V))) f ((1-t)*B+t*C)=
      (1-t)*Diagnostic.plane U.val (symOf (diagnostic S)) f B+t*Diagnostic.plane U.val (symOf (diagnostic V)) f C := by
    simp [Diagnostic.plane,Diagnostic.pairing,symOf,diagnostic,blend];ring
  rw [eqn]
  linarith only [mul_le_mul_of_nonneg_left H (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left K ht.1]

theorem blend_value {S T V W : M3} (hs : closedFace true S) (hv : closedFace true V)
    (q : ℝ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    (1-t)*pairValue S T q+t*pairValue V W q≤pairValue (blend t S V) (blend t T W) q := by
  let L:=diagnostic S
  let R:=diagnostic V
  let X:=q • anchor S+(1-q) • anchor T
  let Y:=q • anchor V+(1-q) • anchor W
  let w:=Fiber.center (blend t L R) (blend t X Y)
  have he : q • anchor (blend t S V)+(1-q) • anchor (blend t T W)=blend t X Y := by
    have ha (M N : M3) : anchor (blend t M N)=blend t (anchor M) (anchor N) := rfl
    rw [ha,ha];dsimp only [blend,X,Y];module
  have hh : (blend t L R).PosDef := (closedFacePositive (blend_face hs hv ht)).submatrix (Fin.succ_injective 2)
  have h1 := mul_le_mul_of_nonneg_left (Fiber.lower ((closedFacePositive hs).submatrix (Fin.succ_injective 2)) X w) (sub_nonneg.mpr ht.2)
  have h2 := mul_le_mul_of_nonneg_left (Fiber.lower ((closedFacePositive hv).submatrix (Fin.succ_injective 2)) Y w) ht.1
  unfold pairValue
  rw [he]
  change (1-t)*Fiber.value L X+t*Fiber.value R Y≤Fiber.value (blend t L R) (blend t X Y)
  rw [←Fiber.attains hh]
  change _≤Fiber.loss (blend t L R) (blend t X Y) w
  apply (add_le_add h1 h2).trans_eq
  simp only [blend,Fiber.loss,Gram.loss,Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,smul_eq_mul,
    add_dotProduct,smul_dotProduct,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul]
  dsimp only [L,R,diagnostic]
  ring

theorem mix_numbers {x y z : ℝ} (h : y∈Icc x z) :
    ∃t∈Icc (0:ℝ) 1,(1-t)*x+t*z=y := by
  by_cases he : z=x
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,by linarith only [h.1,h.2,he]⟩
  have hp : 0<z-x := sub_pos.mpr (lt_of_le_of_ne (h.1.trans h.2) (Ne.symm he))
  refine ⟨(y-x)/(z-x),⟨div_nonneg (sub_nonneg.mpr h.1) hp.le,(div_le_one hp).mpr (by linarith only [h.2])⟩,?_⟩
  field_simp [hp.ne'];ring

end
end ConfidenceBalls.Contact.Peak.Upper
