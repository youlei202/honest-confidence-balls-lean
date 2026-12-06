module

public import ConfidenceBalls.ContactMonotoneBlend
public import ConfidenceBalls.ContactMonotoneZero
public import ConfidenceBalls.ContactJumpHeight

/-! A common feasible half-mixture stays above both pure faces
throughout overlap, with a quantitative one-sided contact gap. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set
open scoped Matrix Topology

noncomputable section

theorem near_half_pair (f : Bool) {C : ℝ} (hc : C∈Diagnostic.feasible f) (hn : (Diagnostic.nearLength f)^2≤C) :
    ∃ S V : M3,Fits f C S V ∧ 1.28<pairValue S V (1/2) := by
  obtain ⟨hc₀,H,hp,hN,hJ⟩ := hc
  have hb := Diagnostic.near_box f hp hn hN hJ
  have ht (i : Bool) := (Diagnostic.Lift.numerical_scale hp hb i).1
  have hm := (Diagnostic.competingIsMinimum hp f).2 (mem_image_of_mem (Diagnostic.nominal H f) (show C∈Ici (0:ℝ) from hc₀))
  have hj (i : Bool) : Diagnostic.competing H i≤1 := by cases i <;> cases f <;> first | exact hJ | exact hm.trans hN
  let S (i : Bool) := Diagnostic.Lift.joint H i
  have eqn (i : Bool) : diagnostic (S i)=H.mat := Diagnostic.Lift.joint_diag H i
  refine ⟨S true,S false,⟨Diagnostic.Lift.lift_accept hp true (ht _) (hj _),Diagnostic.Lift.lift_accept hp false (ht _) (hj _),
    (eqn true).trans (eqn false).symm,?_⟩,Diagnostic.Lift.lower_near hp hb⟩
  rw [eqn,allowed_iff f (Diagnostic.positiveMatrix hp) hc₀,←Diagnostic.nominalAgrees]
  exact hN

theorem overlap_upper (f : Bool) : (Diagnostic.feasible f).Nonempty ∧ BddAbove (Diagnostic.feasible f) ∧
    (Diagnostic.contact f)^2=sSup (Diagnostic.feasible f) := by
  obtain ⟨hh,hp,hn,hj⟩ := Diagnostic.explicitFeasibility f
  have H : Diagnostic.witnessB f∈Diagnostic.feasible f := ⟨hp.le,_,hh,hn.le,hj.le⟩
  have hb : BddAbove (Diagnostic.feasible f) := ⟨(Diagnostic.excludedFrom f)^2,fun b hb=>
    le_of_lt (lt_of_not_ge (fun hh=>Diagnostic.exclusion f hh hb))⟩
  exact ⟨⟨_,H⟩,hb,sq_sqrt (hp.le.trans (le_csSup hb H))⟩

theorem line_witness (f : Bool) {B : ℝ} (hb : 0≤B) (htop : B<(Diagnostic.contact f)^2) :
    ∃ S V : M3,Fits f B S V ∧ 0.98+(1.28-0.98)*B/(Diagnostic.contact f)^2<pairValue S V (1/2) := by
  obtain ⟨hf,hbd,he⟩ := overlap_upper f
  obtain ⟨hn₀,hn⟩ := Diagnostic.near_below_contact f
  have hpos : 0<(Diagnostic.contact f)^2 := sq_pos_of_pos (hn₀.trans_lt hn)
  have ht : max B ((Diagnostic.nearLength f)^2)<sSup (Diagnostic.feasible f) := by
    rw [←he];exact max_lt htop ((sq_lt_sq₀ hn₀ (hn₀.trans hn.le)).mpr hn)
  obtain ⟨C,hC,hc⟩ := exists_lt_of_lt_csSup hf ht
  have hc' := le_csSup hbd hC
  rw [←he] at hc'
  obtain ⟨S,V,hi,hh⟩ := near_half_pair f hC ((le_max_right ..).trans hc.le)
  have cpos := hb.trans_lt ((le_max_left ..).trans_lt hc)
  let t:=B/C
  have htpos : t∈Icc (0:ℝ) 1 := ⟨div_nonneg hb cpos.le,(div_le_one cpos).mpr ((le_max_left ..).trans hc.le)⟩
  have tlt : t<1 := (div_lt_one cpos).mpr ((le_max_left ..).trans_lt hc)
  have hzero : Fits f 0 (baseS true) (baseS false) := by
    refine ⟨base_face _,base_face _,base_diag,(allowed_iff f ((closedFacePositive (base_face true)).submatrix (Fin.succ_injective 2)) le_rfl).mpr (base_nominal f)⟩
  have hmix : (1-t)*0+t*C=B := by dsimp [t];field_simp;ring
  have hfit := blend_fits hzero hi htpos
  rw [hmix] at hfit
  have val := blend_value (T:=baseS false) (W:=V) (base_face true) hi.1 (1/2) htpos
  refine ⟨_,_,hfit,?_⟩
  apply lt_of_lt_of_le _ val
  have hfrac : B/(Diagnostic.contact f)^2≤t := div_le_div_of_nonneg_left hb cpos hc'
  have gap := mul_lt_mul_of_pos_left base_half (sub_pos.mpr tlt)
  have gap' := mul_le_mul_of_nonneg_left hh.le htpos.1
  have eqn : (1.28-0.98)*B/(Diagnostic.contact f)^2=(1.28-0.98)*(B/(Diagnostic.contact f)^2) := by ring
  rw [eqn]
  linarith only [gap,gap',hfrac]

theorem fits_mem {f : Bool} {B q : ℝ} (hb : 0≤B) {S V : M3} (h : Fits f B S V) (hq : q∈Icc (0:ℝ) 1) :
    pairValue S V q∈mixedValues (fun H=>nominalCost H (Diagnostic.coord f) B≤1) :=
  ⟨S,V,q,h.1,h.2.1,h.2.2.1,(allowed_iff f ((closedFacePositive h.1).submatrix (Fin.succ_injective 2)) hb).mp h.2.2.2,hq,rfl⟩

theorem shell_above_line (f : Bool) {B : ℝ} (hb : 0≤B) (htop : B<(Diagnostic.contact f)^2) :
    0.98+(1.28-0.98)*B/(Diagnostic.contact f)^2<shellValue f B := by
  obtain ⟨S,V,hh,hv⟩ := line_witness f hb htop
  exact hv.trans_le (le_csSup (mixed_bounded _) (fits_mem hb hh (by constructor <;> norm_num)))

end
end ConfidenceBalls.Contact.Peak.Upper
