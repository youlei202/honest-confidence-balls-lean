module

public import ConfidenceBalls.ContactPlateauInterval

/-! A strictly interior common pair at zero bias has squared loss
above 0.98 at the half mixing weight for either nominal label. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set
open scoped Matrix Topology

noncomputable section

def baseS : Bool→M3
  | true => fromCertificate 1908150750 (-1469501810) (-569259940) 1345240670 785237550 1427596820
  | false => fromCertificate 1793602370 (-423521450) (-1380235500) 1345240670 785237550 1427596820

def baseT : Bool→M3
  | true => fromCertificate 1170076830 (-1077080310) (-1037658950) 1136299030 1033567710 1127464210
  | false => fromCertificate 1075171570 (-946574000) (-1068667730) 961490710 1011097390 1291955500

private theorem base_pd (f : Bool) : (baseT f).PosDef ∧ (baseS f-baseT f).PosDef := by
  constructor <;> apply pdThree
  all_goals first
    | ext i j;cases f <;> fin_cases i <;> fin_cases j <;> rfl
    | cases f <;> norm_num [baseS,baseT,fromCertificate,sym3,Matrix.det_fin_three]

theorem base_face (f : Bool) : closedFace f (baseS f) := by
  refine ⟨baseT f,(base_pd f).1,(base_pd f).2.posSemidef,?_⟩
  have hh : 1≤(baseT f).det/G.det := by cases f <;> norm_num [baseT,G,fromCertificate,sym3,Matrix.det_fin_three]
  have hl := Diagnostic.logLower_le hh
  rw [faceCost,precision_eq]
  cases f <;> first | rw [show label false=2 by rfl,clean2_inv,traceTwo] | rw [show label true=1 by rfl,clean1_inv,traceTwo]
  all_goals norm_num [baseS,baseT,fromCertificate,sym3,precision,G,clean,
    Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,Matrix.det_fin_three,Diagnostic.logLower] at hl ⊢;linarith only [hl]

theorem base_diag : diagnostic (baseS true)=diagnostic (baseS false) := by
  simp only [baseS,diagnostic_fromCertificate]

theorem base_nominal (f : Bool) : nominalCost (diagnostic (baseS true)) (Diagnostic.coord f) 0≤1 := by
  let H : Diagnostic.Sym := ⟨134524067/10^8,78523755/10^8,142759682/10^8⟩
  have he : H.mat=diagnostic (baseS true) := by ext i j;fin_cases i <;> fin_cases j <;> norm_num [H,Diagnostic.Sym.mat,diagnostic,baseS,fromCertificate,sym3]
  rw [←he,←Diagnostic.nominalAgrees,Diagnostic.nominal,Angular.nominal]
  have h := (Angular.optimizer (v:=1) zero_lt_one 0).2
  norm_num [Angular.root] at h
  simp only [zero_mul,Real.sqrt_zero,zero_div,add_zero,h,sub_zero]
  let y := (13038632926966669/2793750000000000 : ℝ)
  let t := (y-1)/(y+1)
  have heq : (1+t)/(1-t)=y := by norm_num [t,y]
  have hl := Real.sum_range_le_log_div (show 0≤t by norm_num [t,y]) (show t<1 by norm_num [t,y]) 12
  rw [heq] at hl
  norm_num [t,y,Finset.sum_range_succ] at hl
  norm_num [H,Diagnostic.central,Diagnostic.pairing,Diagnostic.Sym.det,Diagnostic.covariance,Diagnostic.precision]
  linarith only [hl]

theorem base_half : 0.98<pairValue (baseS true) (baseS false) (1/2) := by
  norm_num [pairValue,Fiber.value,Gram.loss,Matrix.inv_def,Ring.inverse_eq_inv',Matrix.adjugate_fin_two,Matrix.det_fin_two,
    Matrix.mulVec,dotProduct,Fin.sum_univ_two,diagnostic,anchor,baseS,fromCertificate,sym3,Matrix.smul_apply]

end
end ConfidenceBalls.Contact.Peak.Upper
