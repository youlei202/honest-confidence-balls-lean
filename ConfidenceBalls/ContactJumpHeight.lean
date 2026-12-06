module

public import ConfidenceBalls.ContactJumpLift

/-! A uniform lower bound for the half-mixture on every common
diagnostic sufficiently near identification, on either label. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Diagnostic.Lift

open Matrix Real Set Peak Peak.Upper
open scoped Matrix Topology

noncomputable section

def ax (H : Sym) (f : Bool) := coef f*t H f*colX f
def ay (H : Sym) (f : Bool) := coef f*t H f*colY f

private theorem central_loss (H : Sym) (x y : ℝ) :
    Fiber.loss H.mat (anchor (centralFull H)) ![x,y]=s+form H (x-a₁) (y-a₂) := by
  simp [Fiber.loss,anchor,centralFull,sym3,Sym.mat,Gram.loss,Matrix.mulVec,dotProduct,Fin.sum_univ_two,form];ring

private theorem remainder_form (H : Sym) (f : Bool) (x y : ℝ) :
    form (remainder H f) x y=form H x y-mass H f*(vx H f*x+vy H f*y)^2 := by
  unfold remainder form;ring

private theorem full_loss (H : Sym) (f : Bool) (x y : ℝ) :
    Fiber.loss H.mat (anchor (joint H f)) ![x,y]=s+form H (x-a₁) (y-a₂)+
      mass H f*(2*coef f*r H f*(vx H f*(x-a₁)+vy H f*(y-a₂))+(coef f*r H f)^2) := by
  have he : Fiber.loss H.mat (anchor (joint H f)) ![x,y]=
      Fiber.loss (remainder H f).mat (anchor (centralFull (remainder H f))) ![x,y]+
      mass H f*(coef f*r H f+vx H f*(x-a₁)+vy H f*(y-a₂))^2 := by
    simp [Fiber.loss,anchor,joint,centralFull,sym3,Sym.mat,Gram.loss,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
      residual,Matrix.vecMulVec,row,remainder,Matrix.add_apply]
    ring
  rw [he,central_loss,remainder_form];ring

theorem single_loss {H : Sym} (hp : H.Pos) (f : Bool) (hr : 1<r H f) (w : Fin 2→ℝ) :
    Fiber.loss H.mat (anchor (joint H f)) w=s+(coef f)^2*t H f+
      form H (w 0-a₁+ax H f) (w 1-a₂+ay H f) := by
  have hw : w=![w 0,w 1] := by ext i;fin_cases i <;> rfl
  conv_lhs => rw [hw]
  rw [full_loss]
  let c := coef f*t H f
  have he (x y : ℝ) : form H (x+ax H f) (y+ay H f)=form H x y+2*c*(vx H f*x+vy H f*y)+c^2*z H f := by
    unfold c ax ay vx vy z form;ring
  rw [he]
  have hid := (scale_ids hp hr).2.1
  have hmass : mass H f*r H f=t H f := by unfold mass;field_simp [(zero_lt_one.trans hr).ne']
  dsimp only [c]
  linear_combination (2*coef f*(vx H f*(w 0-a₁)+vy H f*(w 1-a₂))+(coef f)^2*r H f)*hmass-(coef f)^2*t H f*hid

private theorem form_nonneg {H : Sym} (hp : H.Pos) (x y : ℝ) : 0≤form H x y := by
  by_cases hx : x=0
  · by_cases hy : y=0
    · simp [form,hx,hy]
    · exact (formPositive hp (Or.inr hy)).le
  · exact (formPositive hp (Or.inl hx)).le

theorem half_lower {H : Sym} (hp : H.Pos) (hr : ∀f,1<r H f) :
    s+form H (ax H false-ax H true) (ay H false-ay H true)/4≤pairValue (joint H true) (joint H false) (1/2) := by
  let Z := (1/2:ℝ) • anchor (joint H true)+(1-1/2:ℝ) • anchor (joint H false)
  let w := Fiber.center H.mat Z
  change _≤Fiber.value (diagnostic (joint H true)) Z
  rw [joint_diag,←Fiber.attains (positiveMatrix hp)]
  change _≤Fiber.loss H.mat Z w
  rw [show Z=(1/2:ℝ) • anchor (joint H true)+(1-1/2:ℝ) • anchor (joint H false) from rfl,
    Fiber.loss_affine _ _ _ _ (by norm_num : (1/2:ℝ)+(1-1/2)=1),single_loss hp true (hr _) w,single_loss hp false (hr _) w]
  let x := w 0-a₁
  let y := w 1-a₂
  have pos := form_nonneg hp (2*x+ax H true+ax H false) (2*y+ay H true+ay H false)
  have he : 2*form H (x+ax H true) (y+ay H true)+2*form H (x+ax H false) (y+ay H false)-
      form H (ax H false-ax H true) (ay H false-ay H true)=form H (2*x+ax H true+ax H false) (2*y+ay H true+ay H false) := by unfold form;ring
  have ht (f : Bool) : 0≤(coef f)^2*t H f := mul_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr (hr f).le) (column_energy hp f).le)
  change s+_/4 ≤1/2*(s+(coef true)^2*t H true+form H (x+ax H true) (y+ay H true))+
    (1-1/2)*(s+(coef false)^2*t H false+form H (x+ax H false) (y+ay H false))
  linarith only [pos,he,ht true,ht false]

theorem numerical_scale {H : Sym} (hp : H.Pos) (hh : NearBox H) (f : Bool) :
    1<r H f ∧ (if f then 0.25 else 0.215)≤t H f := by
  obtain ⟨ha,hb,hd⟩:=hh
  have hz : 75≤z H f := by cases f <;> norm_num [z,form,colX,colY,Diagnostic.precision] <;> linarith only [ha,hb,hd]
  have hpos : 0<colDiag f := by cases f <;> norm_num [colDiag,Diagnostic.precision]
  have hl : colDiag f<75 := by cases f <;> norm_num [colDiag,Diagnostic.precision]
  have hz₀ := column_energy hp f
  have ht : t H f=1/colDiag f-1/z H f := by unfold t r;field_simp [hpos.ne',hz₀.ne']
  refine ⟨(one_lt_div hpos).mpr (hl.trans_le hz),?_⟩
  rw [ht]
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<75) hz
  cases f <;> norm_num [colDiag,Diagnostic.precision] at hi ⊢ <;> linarith only [hi]

theorem lower_near {H : Sym} (hp : H.Pos) (hh : NearBox H) :
    1.28<pairValue (joint H true) (joint H false) (1/2) := by
  have hs₀ := (numerical_scale hp hh false).2
  have hs₁ := (numerical_scale hp hh true).2
  let x := ax H false-ax H true
  let y := -(ay H false-ay H true)
  have hx : 0.84≤x := by
    dsimp [x,ax,coef,a₁,a₂,colX,Diagnostic.precision] at hs₀ hs₁ ⊢
    linarith only [hs₀,hs₁]
  have hy : 0.75≤y := by
    dsimp [y,ay,coef,a₁,a₂,colY,Diagnostic.precision] at hs₀ hs₁ ⊢
    linarith only [hs₀,hs₁]
  have h₀x : 0≤x := by linarith only [hx]
  have h₀y : 0≤y := by linarith only [hy]
  have ha := mul_le_mul hh.1 (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.84) hx 2) (sq_nonneg _) (by linarith only [hh.1] : 0≤H.a)
  have hd := mul_le_mul hh.2.2 (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.75) hy 2) (sq_nonneg _) (by linarith only [hh.2.2] : 0≤H.d)
  have hb : 1.88≤-2*H.b := by linarith only [hh.2.1]
  have hm := mul_le_mul hb (mul_le_mul hx hy (by norm_num) h₀x) (by norm_num : (0:ℝ)≤0.84*0.75) (by linarith only [hb] : 0≤-2*H.b)
  apply lt_of_lt_of_le _ (half_lower hp (fun f=>(numerical_scale hp hh f).1))
  have hyid : ay H false-ay H true = -y := by dsimp [y];ring
  rw [hyid]
  change (1.28:ℝ)<s+form H x (-y)/4
  unfold s form
  nlinarith only [ha,hd,hm]

end
end ConfidenceBalls.Contact.Diagnostic.Lift
