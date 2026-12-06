module

public import ConfidenceBalls.ContactPlateauWorked

/-! Three perturbed Gaussian supporting planes force every diagnostic
near either worked contact into a region with widely separated
conditional centers. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Diagnostic

open Matrix Real Set
open scoped Matrix Topology

noncomputable section

def nearLength (f : Bool) : ℝ := if f then 3.14935335 else 2.91066819

def nearPrecision (f : Bool) (k : Fin 3) : Sym :=
  let W := nominalPrecision f
  ⟨W.a+(if k=0 then 2/10000 else 0), W.b-(if k=1 then 1/10000 else 0),
    W.d+(if k=2 then 2/10000 else 0)⟩

def nearCoord (H : Sym) : Fin 3→ℝ := ![-H.a,H.b,-H.d]
def nearLimit : Fin 3→ℝ := ![-2.69,-0.94,-3.15]

private theorem near_data (f : Bool) (k : Fin 3) :
    let U := nearPrecision f k
    let V := alternativePrecision f
    let d := covariance.det*U.det
    let g := covariance.det*V.det
    U.Pos ∧ V.Pos ∧ 0≤slope U f ∧ 0≤slope V (!f) ∧ 1≤d ∧
      g⁻¹≤∑ j ∈ Finset.range 10,(0.1328037218:ℝ)^j/(j.factorial:ℝ) ∧
      1+dualRatio-(logLower d-dualRatio*0.1328037218)/2-(nearLength f)^2*slope U f≤nearLimit k/10000 := by
  cases f <;> fin_cases k <;> norm_num [nearLength,nearLimit,nearPrecision,nominalPrecision,alternativePrecision,shifted,normal,
    dualRatio,precision,covariance,slope,colX,colY,colDiag,Sym.Pos,Sym.det,Sym.adj,form,invForm,logLower,
    Finset.sum_range_succ,Nat.factorial_succ]

private theorem near_balance (f : Bool) (k : Fin 3) (H : Sym) :
    (pairing precision H-pairing (nearPrecision f k) H)/2+dualRatio*(pairing precision H-pairing (alternativePrecision f) H)/2=
      nearCoord H k/10000 := by
  cases f <;> fin_cases k <;> norm_num [nearCoord,nearPrecision,nominalPrecision,alternativePrecision,shifted,normal,
    dualRatio,precision,pairing] <;> ring

def NearBox (H : Sym) : Prop := 2.69≤H.a ∧ H.b≤-0.94 ∧ 3.15≤H.d

theorem near_box (f : Bool) {H : Sym} (hp : H.Pos) {B : ℝ} (hb : (nearLength f)^2≤B)
    (hn : nominal H f B≤1) (hj : competing H (!f)≤1) : NearBox H := by
  have hc : 0<covariance.det := by norm_num [covariance,Sym.det]
  have hw : 0≤dualRatio := by norm_num [dualRatio]
  have allK (k : Fin 3) : nearCoord H k≤nearLimit k := by
    obtain ⟨hu,hv,hs,hs',hd,hg,hwit⟩ := near_data f k
    have H₁ := (directionalSupport hp hu f ((sq_nonneg _).trans hb)).trans hn
    have H₂ := mul_le_mul_of_nonneg_left ((competingSupport hp hv (!f) hs').trans hj) hw
    have hl := logLower_le hd
    have hlog := (log_le_iff_le_exp (inv_pos.mpr (mul_pos hc hv.2))).mpr
      (hg.trans (sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.1328037218) 10))
    rw [log_inv] at hlog
    linarith only [H₁,H₂,hl,mul_le_mul_of_nonneg_left hlog hw,hwit,near_balance f k H,
      mul_le_mul_of_nonneg_right hb hs]
  have ha := allK 0
  have hb' := allK 1
  have hd := allK 2
  norm_num [nearCoord,nearLimit] at ha hb' hd
  exact ⟨by linarith,by linarith,by linarith⟩

theorem near_below_contact (f : Bool) : 0≤nearLength f ∧ nearLength f<contact f := by
  have h := (contactBracket f).1
  cases f <;> norm_num [nearLength,lowerEndpoint] at h ⊢ <;> linarith

end
end ConfidenceBalls.Contact.Diagnostic
