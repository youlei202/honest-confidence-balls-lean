module

public import ConfidenceBalls.ContactPlateauCorners

/-! Strict exclusion of all squared lengths outside the published
outer endpoint enclosures, throughout the near-maximizing box. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Diagnostic

open Matrix Real Set
open scoped Matrix

noncomputable section

def outerPrecision : Bool→Bool→Sym
  | false,false => ⟨4.01011307,-2.85470959,2.73168787⟩
  | false,true => ⟨5.00956238,-3.66676215,3.39148058⟩
  | true,false => ⟨3.24192705,-2.91607333,3.50221541⟩
  | true,true => ⟨3.89722363,-3.60497486,4.22644522⟩

def minusLog : Bool→Bool→ℝ
  | false,false => 0.24379308
  | false,true => 0.00974993
  | true,false => 0.22772583
  | true,true => 0.02944515

private theorem outer_data (v : Flags) (f right : Bool) :
    let W := outerPrecision f right
    let B := (outerLength f right)^2
    let y := minusLog f right
    W.Pos ∧ 0≤y ∧ (covariance.det*W.det)⁻¹≤∑ j ∈ Finset.range 10,y^j/(j.factorial:ℝ) ∧
      (if right then 0≤slope W f else slope W f≤0) ∧
      1<(pairing precision (corner v)-pairing W (corner v))/2-y/2+B*slope W f := by
  obtain ⟨a,b,c⟩ := v
  cases a <;> cases b <;> cases c <;> cases f <;> cases right <;>
    norm_num [corner,outerPrecision,outerLength,minusLog,Sym.Pos,Sym.det,covariance,slope,colDiag,colX,colY,precision,
      invForm,form,Sym.adj,pairing,Finset.sum_range_succ,Nat.factorial_succ]

theorem outside_at_corner (v : Flags) (f right : Bool) :
    1<plane (outerPrecision f right) (corner v) f ((outerLength f right)^2) := by
  obtain ⟨hW,hy,hs,_,h⟩ := outer_data v f right
  have hc : 0<covariance.det := by norm_num [covariance,Sym.det]
  have hl := (log_le_iff_le_exp (inv_pos.mpr (mul_pos hc hW.2))).mpr (hs.trans (sum_le_exp_of_nonneg hy 10))
  rw [log_inv] at hl
  unfold plane
  linarith only [h,hl]

theorem box_outer {H : Sym} (h : Peak.Upper.PeakBox H.mat) (hH : H.Pos) (f : Bool) {B : ℝ} (hB : 0≤B)
    (hout : B≤(outerLength f false)^2 ∨ (outerLength f true)^2≤B) : 1<nominal H f B := by
  have side (right : Bool) (hb : if right then (outerLength f right)^2≤B else B≤(outerLength f right)^2) : 1<nominal H f B := by
    let W := outerPrecision f right
    obtain ⟨v,hv⟩ := plane_min h W f ((outerLength f right)^2)
    obtain ⟨hW,_,_,hs,_⟩ := outer_data v f right
    have H₀ := (outside_at_corner v f right).trans_le hv
    have h₁ : (outerLength f right)^2*slope W f≤B*slope W f := by
      cases right
      · exact mul_le_mul_of_nonpos_right hb hs
      · exact mul_le_mul_of_nonneg_right hb hs
    have h₂ : plane W H f ((outerLength f right)^2)≤plane W H f B := by unfold plane;linarith only [h₁]
    exact (H₀.trans_le h₂).trans_le (directionalSupport hH hW f hB)
  rcases hout with hh|hh
  · exact side false hh
  · exact side true hh

end
end ConfidenceBalls.Contact.Diagnostic
