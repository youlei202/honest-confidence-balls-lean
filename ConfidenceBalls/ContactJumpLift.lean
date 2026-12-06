module

public import ConfidenceBalls.ContactJumpBox
public import ConfidenceBalls.MultiGaussianMarginal

/-! Explicit joint Gram lifts for either reliable registry on a common
diagnostic. Their central Gaussian part regresses the trusted study on
the differences; their residual part has rank one. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Diagnostic.Lift

open Matrix Real Set Peak Peak.Upper
open scoped Matrix Topology

noncomputable section

def a₁ : ℝ := 1320/2235
def a₂ : ℝ := 790/2235
def s : ℝ := 191/2235
def coef (f : Bool) : ℝ := if f then a₂ else a₁

def vx (H : Sym) (f : Bool) := H.a*colX f+H.b*colY f
def vy (H : Sym) (f : Bool) := H.b*colX f+H.d*colY f
def r (H : Sym) (f : Bool) := z H f/colDiag f
def t (H : Sym) (f : Bool) := (r H f-1)/z H f
def mass (H : Sym) (f : Bool) := t H f/r H f

def remainder (H : Sym) (f : Bool) : Sym :=
  let v := vx H f
  let w := vy H f
  let k := mass H f
  ⟨H.a-k*v^2,H.b-k*v*w,H.d-k*w^2⟩

def centralFull (H : Sym) : M3 :=
  sym3 (s+form H a₁ a₂) (-a₁*H.a-a₂*H.b) (-a₁*H.b-a₂*H.d) H.a H.b H.d

def row (H : Sym) (f : Bool) : Fin 3→ℝ :=
  ![coef f*r H f-a₁*vx H f-a₂*vy H f,vx H f,vy H f]

def residual (H : Sym) (f : Bool) := mass H f • vecMulVec (row H f) (row H f)
def joint (H : Sym) (f : Bool) := centralFull (remainder H f)+residual H f

theorem joint_diag (H : Sym) (f : Bool) : diagnostic (joint H f)=H.mat := by
  ext i j
  change (centralFull (remainder H f)) i.succ j.succ+mass H f*(row H f i.succ*row H f j.succ)=H.mat i j
  fin_cases i <;> fin_cases j <;> simp [centralFull,remainder,Sym.mat,sym3,row] <;> ring

theorem scale_ids {H : Sym} (hp : H.Pos) {f : Bool} (hr : 1<r H f) :
    0<mass H f ∧ t H f*z H f=r H f-1 ∧ mass H f*z H f=(r H f-1)/r H f ∧ r H f*colDiag f=z H f := by
  have hz := column_energy hp f
  have h : 0<colDiag f := by cases f <;> norm_num [colDiag,Diagnostic.precision]
  have hr' : 0<r H f := zero_lt_one.trans hr
  have ht : 0<t H f := div_pos (sub_pos.mpr hr) hz
  refine ⟨div_pos ht hr',by unfold t;field_simp,by unfold mass t;field_simp,by unfold r;field_simp⟩

private theorem rem_det (H : Sym) (f : Bool) :
    (remainder H f).det=H.det*(1-mass H f*z H f) := by
  unfold remainder Sym.det z vx vy form;ring

theorem central_pd {H : Sym} (hh : H.Pos) : (centralFull H).PosDef := by
  have hs : 0<s := by norm_num [s]
  have hx := formPositive hh (x := a₁) (y := a₂) (Or.inl (by norm_num [a₁]))
  apply pdThree
  · ext i j;fin_cases i <;> fin_cases j <;> rfl
  · exact add_pos hs hx
  · change 0<(s+form H a₁ a₂)*H.a-(-a₁*H.a-a₂*H.b)^2
    have e : (s+form H a₁ a₂)*H.a-(-a₁*H.a-a₂*H.b)^2=s*H.a+H.det*a₂^2 := by unfold form Sym.det;ring
    exact e ▸ add_pos_of_pos_of_nonneg (mul_pos hs hh.1) (mul_nonneg hh.2.le (sq_nonneg _))
  · have e : (centralFull H).det=s*H.det := by simp [centralFull,Sym.det,sym3,form,Matrix.det_fin_three];ring
    exact e ▸ mul_pos hs hh.2

private theorem rem_spec {H : Sym} (hp : H.Pos) {f : Bool} (hr : 1<r H f) :
    (remainder H f).Pos ∧ (remainder H f).det=H.det/r H f := by
  have h := scale_ids hp hr
  have hr' : 0<r H f := zero_lt_one.trans hr
  have e : 1-mass H f*z H f=1/r H f := by rw [h.2.2.1];field_simp;ring
  have hd : (remainder H f).det=H.det/r H f := by rw [rem_det,e];ring
  have b : (vx H f)^2≤H.a*z H f := by
    have h₀ : H.a*z H f-(vx H f)^2=H.det*(colY f)^2 := by unfold vx z form Sym.det;ring
    nlinarith only [h₀,mul_nonneg hp.2.le (sq_nonneg (colY f))]
  have hl : 0<H.a*(1-mass H f*z H f) := by rw [e];exact mul_pos hp.1 (one_div_pos.mpr hr')
  exact ⟨⟨by change 0<H.a-mass H f*(vx H f)^2;nlinarith only [hl,mul_le_mul_of_nonneg_left b h.1.le],
    hd ▸ div_pos hp.2 hr'⟩,hd⟩

def dx (H : Sym) (f : Bool) := vx H f-(if f then 0 else r H f)
def dy (H : Sym) (f : Bool) := vy H f-(if f then r H f else 0)

private theorem projected_penalty {H : Sym} (hp : H.Pos) {f : Bool} (hr : 1<r H f) :
    (((clean (label f) G)⁻¹*clean (label f) (residual H f)).trace)≤mass H f*form Diagnostic.precision (dx H f) (dy H f) := by
  let g := (![0,label f] : Fin 2→Fin 3)
  have hg : Function.Injective g := by intro i j hh;cases f <;> fin_cases i <;> fin_cases j <;> simp [g,label] at hh ⊢
  let u := (![-a₁*dx H f-a₂*dy H f,dx H f,dy H f] : Fin 3→ℝ)
  have eqn : (fun i=>u (g i))=(fun i=>row H f (g i)) := by
    funext i;cases f <;> fin_cases i <;> simp [coef,g,u,row,dx,dy,label] <;> ring
  have hl := MultiGaussian.mahalanobis_marginal designPositive.2 g hg u
  rw [eqn] at hl
  have hquad : Gram.loss G⁻¹ u=form Diagnostic.precision (dx H f) (dy H f) := by
    rw [precision_eq];norm_num [Gram.loss,u,Peak.precision,sym3,a₁,a₂,Diagnostic.precision,form,
      Matrix.mulVec,dotProduct,Fin.sum_univ_three];ring
  rw [hquad] at hl
  apply le_trans (le_of_eq _) (mul_le_mul_of_nonneg_left hl (scale_ids hp hr).1.le)
  rw [clean_is_principal,clean_is_principal]
  change ((G.submatrix g g)⁻¹*(residual H f).submatrix g g).trace=_
  have hres : (residual H f).submatrix g g=mass H f • vecMulVec (fun i=>row H f (g i)) (fun i=>row H f (g i)) := rfl
  rw [hres,Matrix.mul_smul,trace_smul,mul_vecMulVec,trace_vecMulVec,dotProduct_comm];rfl

private theorem central_diagnostics (H : Sym) : (Peak.G⁻¹*centralFull H).trace=1+pairing Diagnostic.precision H ∧
    (centralFull H).det=s*H.det := by
  rw [precision_eq]
  constructor
  · norm_num [centralFull,Peak.precision,Diagnostic.precision,sym3,s,a₁,a₂,form,pairing,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three];ring
  · simp [centralFull,sym3,form,Sym.det,Matrix.det_fin_three];ring

private theorem energy {H : Sym} (hp : H.Pos) {f : Bool} (hr : 1<r H f) :
    pairing Diagnostic.precision (remainder H f)+mass H f*form Diagnostic.precision (dx H f) (dy H f)=
      pairing Diagnostic.precision H-(r H f-1) := by
  have a : pairing Diagnostic.precision (remainder H f)=pairing Diagnostic.precision H-
      mass H f*form Diagnostic.precision (vx H f) (vy H f) := by unfold remainder pairing form;ring
  have b : form Diagnostic.precision (dx H f) (dy H f)=form Diagnostic.precision (vx H f) (vy H f)-
      2*r H f*z H f+(r H f)^2*colDiag f := by
    cases f <;> simp [dx,dy,z,vx,vy,colDiag,colX,colY,form,Diagnostic.precision] <;> ring
  obtain ⟨_,hu,_,he⟩ := scale_ids hp hr
  have hm : mass H f*r H f=t H f := by unfold mass;field_simp [(zero_lt_one.trans hr).ne']
  rw [a,b]
  linear_combination (mass H f*r H f)*he - (z H f)*hm - hu

theorem lift_accept {H : Sym} (hp : H.Pos) (f : Bool) (hr : 1<r H f) (hc : competing H f≤1) :
    closedFace f (joint H f) := by
  obtain ⟨hpos,hd⟩ := rem_spec hp hr
  let T := centralFull (remainder H f)
  have hs : 0<s := by norm_num [s]
  have hv : 0<covariance.det := by norm_num [covariance,Sym.det]
  have hr' := zero_lt_one.trans hr
  have hres : joint H f-T=residual H f := add_sub_cancel_left _ _
  have psd : (residual H f).PosSemidef := by
    apply Matrix.PosSemidef.smul _ (scale_ids hp hr).1.le
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (row H f)
  refine ⟨T,central_pd hpos,hres ▸ psd,?_⟩
  have hpen := projected_penalty hp hr
  have cc := central_diagnostics (remainder H f)
  have hG : G.det=s*covariance.det := by norm_num [G,sym3,s,covariance,Sym.det,Matrix.det_fin_three]
  unfold faceCost
  rw [hres,show T=centralFull (remainder H f) from rfl,cc.1,cc.2,hd,hG]
  rw [show s*(H.det/r H f)/(s*covariance.det)=(H.det/covariance.det)/r H f by field_simp]
  rw [log_div (div_pos hp.2 hv).ne' hr'.ne']
  change central _-Angular.positiveCost 1 (r _ f)≤1 at hc
  rw [Angular.positiveCost,ite_eq_left hr,div_one,one_mul,central] at hc
  linarith only [hc,hpen,energy hp hr]

end
end ConfidenceBalls.Contact.Diagnostic.Lift
