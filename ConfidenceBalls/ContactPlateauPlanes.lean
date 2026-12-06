module

public import ConfidenceBalls.ContactDiagnostic

/-! The exact noncentral diagnostic cost admits a supporting affine
function at every positive diagnostic and every nonnegative squared
length. This includes zero bias. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Diagnostic

open Matrix Real Set
open scoped Matrix

noncomputable section

def plane (W H : Sym) (f : Bool) (B : ℝ) :=
  (pairing precision H-pairing W H)/2+log (covariance.det*W.det)/2+B*slope W f

def precisionAt (H : Sym) (t x y : ℝ) : Sym :=
  ⟨H.d/H.det+t*x^2,-H.b/H.det+t*x*y,H.a/H.det+t*y^2⟩

private theorem update_det {H : Sym} (h : H.det≠0) (t x y : ℝ) :
    (precisionAt H t x y).det=(1+t*form H x y)/H.det := by
  change (H.d/H.det+t*x^2)*(H.a/H.det+t*y^2)-(-H.b/H.det+t*x*y)^2=(1+t*form H x y)/H.det
  field_simp [h]
  unfold Sym.det form
  ring

private theorem update_trace {H : Sym} (h : H.det≠0) (t x y : ℝ) :
    pairing (precisionAt H t x y) H=2+t*form H x y := by
  unfold pairing precisionAt form
  field_simp [h]
  unfold Sym.det
  ring

private theorem update_adjugate {H : Sym} (h : H.det≠0) (t x y : ℝ) :
    form (precisionAt H t x y).adj x y=form H x y/H.det := by
  unfold form Sym.adj precisionAt
  field_simp [h]
  ring

theorem column_energy {H : Sym} (h : H.Pos) (f : Bool) : 0<z H f := by
  apply formPositive h
  left
  cases f <;> norm_num [colX,precision]

theorem nominal_tangent {H : Sym} (hH : H.Pos) (f : Bool) {B : ℝ} (hB : 0≤B) :
    ∃ W : Sym,W.Pos ∧ plane W H f B=nominal H f B := by
  let z₀ := z H f
  let r := Angular.root 1 (√(B*z₀))
  have hr : 0<r := by unfold r Angular.root;positivity
  have hz : 0<z₀ := column_energy hH f
  have hh := sq_sqrt (show 0≤1^2+4*(√(B*z₀))^2 by positivity)
  have he : r^2=r+B*z₀ := by
    dsimp [r,Angular.root]
    rw [sq_sqrt (mul_nonneg hB hz.le)] at hh ⊢
    linear_combination hh/4
  have hu : B/r*z₀=r-1 := by field_simp [hr.ne'];nlinarith only [he]
  let W := precisionAt H (B/r) (colX f) (colY f)
  have hd : W.det=r/H.det := by
    dsimp only [W];rw [update_det hH.2.ne',← show z₀=form H (colX f) (colY f) from rfl,hu];ring
  have hD : 0<H.d := by exact (positiveMatrix hH).diag_pos (i:=1)
  have hW : W.Pos := ⟨by change 0<H.d/H.det+(B/r)*(colX f)^2;positivity [hH.2],hd ▸ div_pos hr hH.2⟩
  have ht : pairing W H=1+r := by
    dsimp only [W];rw [update_trace hH.2.ne',← show z₀=form H (colX f) (colY f) from rfl,hu];ring
  have hi : invForm W (colX f) (colY f)=z₀/r := by
    rw [invForm,hd,show W=precisionAt H (B/r) (colX f) (colY f) from rfl,update_adjugate hH.2.ne']
    field_simp [hr.ne',hH.2.ne'];rfl
  have hcov : 0<covariance.det := by norm_num [covariance,Sym.det]
  refine ⟨W,hW,?_⟩
  rw [plane,ht,nominal,Angular.nominal,(Angular.optimizer zero_lt_one _).2,slope,hi,central,hd]
  rw [log_mul hcov.ne' (div_pos hr hH.2).ne',log_div hr.ne' hH.2.ne',log_div hH.2.ne' hcov.ne']
  change _=((pairing precision H-2-(log H.det-log covariance.det))/2+B*colDiag f/2)-(r-1-1/2*log (r/1))
  rw [div_one]
  linear_combination -(1/2)*hu

end
end ConfidenceBalls.Contact.Diagnostic
