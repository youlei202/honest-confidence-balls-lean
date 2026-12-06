module

public import ConfidenceBalls.ContactPlateauInterval

/-! Three strictly feasible primal pairs from the computational supplement
give explicit quadratic lower bounds throughout the weight grid. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set
open scoped Matrix Topology

noncomputable section

def primalS : Fin 3→Bool→M3
  | 0,true => fromCertificate 3037360798 (-2925655392) 1028964092 2950148895 (-902357583) 3293037391
  | 0,false => fromCertificate 2979440908 1006588890 (-3009367140) 2950148895 (-902357583) 3293037391
  | 1,true => fromCertificate 3037720237 (-2923066884) 1038647256 2947450631 (-911605005) 3315298361
  | 1,false => fromCertificate 2984303502 1016072994 (-3031348613) 2947450631 (-911605005) 3315298361
  | 2,true => fromCertificate 3037363151 (-2917612142) 1040301122 2942135532 (-913218130) 3324678175
  | 2,false => fromCertificate 2984053705 1017809979 (-3040535980) 2942135532 (-913218130) 3324678175

def primalT : Fin 3→Bool→M3
  | 0,true => fromCertificate 1102214573 (-1091032566) (-1016411008) 1210826439 1036767862 1131110292
  | 0,false => fromCertificate 1053091479 (-946108681) (-1105127311) 970702998 1027927504 1410651398
  | 1,true => fromCertificate 1102814389 (-1089782373) (-1016886977) 1210449075 1035972180 1131570817
  | 1,false => fromCertificate 1047555467 (-942050705) (-1109746041) 967675645 1031205667 1408720813
  | 2,true => fromCertificate 1104559757 (-1088263579) (-1018094502) 1210703076 1034999914 1132484767
  | 2,false => fromCertificate 1044572824 (-939870260) (-1112348199) 966045527 1033062673 1407715738

def lowA : Fin 3→ℤ := ![21705795,20022832,19098133]
def lowB : Fin 3→ℤ := ![781929518,787800541,789945168]
def highD : Fin 3→ℤ := ![790631787,794536958,795232863]
def lowerQuadratic (k : Fin 3) (q : ℝ) :=
  ((lowA k:ℝ)+(lowB k:ℝ)*q-(highD k:ℝ)*q^2)/10^8

private theorem primal_cost (k : Fin 3) (f : Bool) : faceCost (label f) (primalS k f) (primalT k f)<1 := by
  have hh : 1≤(primalT k f).det/G.det := by
    fin_cases k <;> cases f <;> norm_num [primalT,G,fromCertificate,sym3,Matrix.det_fin_three]
  have h := Diagnostic.logLower_le hh
  rw [faceCost,precision_eq]
  cases f <;> first | rw [show label false=2 by rfl,clean2_inv,traceTwo] | rw [show label true=1 by rfl,clean1_inv,traceTwo]
  all_goals
    fin_cases k <;> norm_num [primalS,primalT,fromCertificate,sym3,precision,G,clean,
      Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,Matrix.det_fin_three,Diagnostic.logLower] at h ⊢ <;> linarith only [h]

private theorem primal_pd (k : Fin 3) (f : Bool) :
    (primalT k f).PosDef ∧ (primalS k f-primalT k f).PosDef := by
  constructor <;> apply pdThree
  all_goals first
    | ext i j;fin_cases k <;> cases f <;> fin_cases i <;> fin_cases j <;> rfl
    | fin_cases k <;> cases f <;> norm_num [primalS,primalT,fromCertificate,sym3,Matrix.det_fin_three]

theorem primal_face (k : Fin 3) (f : Bool) : closedFace f (primalS k f) :=
  ⟨_,(primal_pd k f).1,(primal_pd k f).2.posSemidef,(primal_cost k f).le⟩

theorem primal_same (k : Fin 3) : diagnostic (primalS k true)=diagnostic (primalS k false) := by
  fin_cases k <;> simp only [primalS,diagnostic_fromCertificate]

theorem lower_witness (k : Fin 3) (q : ℝ) (hq : 0≤q) :
    lowerQuadratic k q≤Fiber.value (diagnostic (primalS k true))
      (q • anchor (primalS k true)+(1-q) • anchor (primalS k false)) := by
  fin_cases k <;>
    norm_num [lowerQuadratic,lowA,lowB,highD,Fiber.value,Gram.loss,Matrix.inv_def,Ring.inverse_eq_inv',
      Matrix.adjugate_fin_two,Matrix.det_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two,diagnostic,anchor,
      primalS,fromCertificate,sym3,Matrix.smul_apply] <;> nlinarith only [sq_nonneg q,hq]

end
end ConfidenceBalls.Contact.Peak.Upper
