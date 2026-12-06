module

public import ConfidenceBalls.ContactMonotoneProfile

/-! Continuity of the closed mixed program, including its endpoint at contact. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set Filter
open scoped Matrix Topology

noncomputable section

def reached (f : Bool) (k : ℝ→ℝ) : Set ℝ :=
  {B | ∃ z∈candidates,allowed f (diagnostic z.1) B ∧ k B≤objective z}

theorem reached_closed (f : Bool) {k : ℝ→ℝ} (hk : Continuous k) : IsClosed (reached f k) := by
  let _ : CompactSpace candidates := isCompact_iff_compactSpace.mp compact_candidates
  let U := {z : candidates×ℝ | allowed f (diagnostic z.1.val.1) z.2}∩{z : candidates×ℝ | k z.2≤objective z.1.val}
  have hobj : Continuous (fun z : candidates×ℝ=>objective z.1.val) := continuous_objective.domRestrict.comp continuous_fst
  have hd : Continuous (fun z : candidates×ℝ=>diagnostic z.1.val.1) := by unfold diagnostic Matrix.submatrix;fun_prop
  have he : Prod.snd '' U=reached f k := by
    ext B
    constructor
    · rintro ⟨⟨⟨z,hz⟩,b⟩,⟨ha,hv⟩,rfl⟩
      exact ⟨z,hz,ha,hv⟩
    · rintro ⟨z,hz,ha,hv⟩
      exact ⟨(⟨z,hz⟩,B),⟨ha,hv⟩,rfl⟩
  rw [←he]
  exact isClosedMap_snd_of_compactSpace _ ((allowed_closed hd continuous_snd f).inter (isClosed_le (hk.comp continuous_snd) hobj))

def approachLine (f : Bool) (B : ℝ) : ℝ := 0.98+(1.28-0.98)*B/(Diagnostic.contact f)^2

theorem reach_line (f : Bool) : Icc 0 ((Diagnostic.contact f)^2) ⊆ reached f (approachLine f) := by
  have ht := center_before_contact f
  have hp := sq_pos_of_pos (ht.1.trans_lt ht.2)
  rw [←closure_Ico hp.ne]
  apply closure_minimal _ (reached_closed f (by unfold approachLine;fun_prop))
  intro B hB
  obtain ⟨S,V,h,v⟩ := line_witness f hB.1 hB.2
  exact ⟨(S,V,1/2),⟨h.1,h.2.1,h.2.2.1,by constructor <;> norm_num⟩,h.2.2.2,v.le⟩

theorem shell_optimum_closed (f : Bool) {B : ℝ} (hb : B∈Icc 0 ((Diagnostic.contact f)^2)) :
    ∃ (S V : M3) (q : ℝ), Fits f B S V ∧ q∈Icc (0:ℝ) 1 ∧ pairValue S V q=shellValue f B := by
  obtain ⟨⟨S,V,p⟩,⟨hs,hv,same,hp⟩,ha,_⟩ := reach_line f hb
  obtain ⟨S',V',q,hs',hv',same',hn,hq,eqn⟩ := (compact_shell f hb.1).sSup_mem
    ⟨_,fits_mem hb.1 (show Fits f B S V from ⟨hs,hv,same,ha⟩) hp⟩
  exact ⟨S',V',q,⟨hs',hv',same',(allowed_iff f ((closedFacePositive hs').submatrix (Fin.succ_injective 2)) hb.1).mpr hn⟩,hq,eqn.symm⟩

theorem reach_bound_iff (f : Bool) {B : ℝ} (hb : B∈Icc 0 ((Diagnostic.contact f)^2)) (k : ℝ→ℝ) :
    B∈reached f k ↔ k B≤shellValue f B := by
  constructor
  · rintro ⟨⟨S,V,q⟩,⟨hs,hv,he,hq⟩,ha,hh⟩
    exact hh.trans (le_csSup (mixed_bounded _) (fits_mem hb.1 (show Fits f B S V from ⟨hs,hv,he,ha⟩) hq))
  · intro h
    obtain ⟨S,V,q,hfit,hq,eqn⟩ := shell_optimum_closed f hb
    exact ⟨(S,V,q),⟨hfit.1,hfit.2.1,hfit.2.2.1,hq⟩,hfit.2.2.2,h.trans eqn.ge⟩

theorem at_contact_height (f : Bool) : 1.28≤shellValue f ((Diagnostic.contact f)^2) := by
  have hb : (Diagnostic.contact f)^2∈Icc 0 ((Diagnostic.contact f)^2) := right_mem_Icc.mpr (sq_nonneg _)
  have hh := (reach_bound_iff f hb _).mp (reach_line f hb)
  have ht := center_before_contact f
  have hp := sq_pos_of_pos (ht.1.trans_lt ht.2)
  simpa [approachLine,mul_div_assoc,hp.ne'] using hh

theorem pair_nonneg {S V : M3} (hs : closedFace true S) (hv : closedFace false V)
    (same : diagnostic S=diagnostic V) {q : ℝ} (hq : q∈Icc (0:ℝ) 1) : 0≤pairValue S V q := by
  obtain ⟨x,y,D,hx,hy,hD,_,sh⟩ := pair_quadratic hs hv same
  rw [sh]
  nlinarith only [mul_nonneg hx hq.1,mul_nonneg hy (sub_nonneg.mpr hq.2),mul_nonneg (mul_nonneg hD hq.1) (sub_nonneg.mpr hq.2)]

theorem blend_floor (f : Bool) {x z : ℝ} (hx : x∈Icc 0 ((Diagnostic.contact f)^2))
    (hz : z∈Icc 0 ((Diagnostic.contact f)^2)) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    (1-t)*shellValue f x≤shellValue f ((1-t)*x+t*z) := by
  obtain ⟨S,V,q,h,hq,eqn⟩ := shell_optimum_closed f hx
  obtain ⟨A,T,_,h',_,_⟩ := shell_optimum_closed f hz
  have he := blend_fits h h' ht
  have hg := blend_value (T:=V) (W:=T) h.1 h'.1 q ht
  have hpos := pair_nonneg h'.1 h'.2.1 h'.2.2.1 hq
  have hn := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx.1) (mul_nonneg ht.1 hz.1)
  apply le_trans _ (le_csSup (mixed_bounded _) (fits_mem hn he hq))
  rw [←eqn]
  linarith only [hg,mul_nonneg ht.1 hpos]

theorem local_floor (f : Bool) {x y : ℝ} (hx : x∈Icc 0 ((Diagnostic.contact f)^2))
    (hy : y∈Icc 0 ((Diagnostic.contact f)^2)) :
    (1-max ((x-y)/x) ((y-x)/((Diagnostic.contact f)^2-x)))*shellValue f x≤shellValue f y := by
  let T := (Diagnostic.contact f)^2
  have hT : T∈Icc 0 T := ⟨sq_nonneg _,le_rfl⟩
  have hz : (0:ℝ)∈Icc 0 T := ⟨le_rfl,hT.1⟩
  rcases lt_trichotomy y x with h|rfl|h
  · have hp := hy.1.trans_lt h
    have hu : (x-y)/x∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr h.le) hp.le,(div_le_one hp).mpr (sub_le_self _ hy.1)⟩
    rw [max_eq_left ((div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sub_nonneg.mpr hx.2)).trans hu.1)]
    have he : (1-(x-y)/x)*x+((x-y)/x)*0=y := by field_simp;ring
    simpa only [he] using blend_floor f hx hz hu
  · simp
  · have hp : 0<T-x := sub_pos.mpr (h.trans_le hy.2)
    have hu : (y-x)/(T-x)∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr h.le) hp.le,(div_le_one hp).mpr (sub_le_sub_right hy.2 _)⟩
    rw [max_eq_right ((div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hx.1).trans hu.1)]
    have he : (1-(y-x)/(T-x))*x+((y-x)/(T-x))*T=y := by field_simp [hp.ne'];ring
    simpa only [he] using blend_floor f hx hT hu

theorem shell_continuous (f : Bool) : ContinuousOn (shellValue f) (Icc 0 ((Diagnostic.contact f)^2)) := by
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let low (y : ℝ) := (1-max ((x-y)/x) ((y-x)/((Diagnostic.contact f)^2-x)))*shellValue f x
    have hcont : Continuous low := by unfold low;fun_prop
    have hh : a<low x := by simpa [low]
    have hn := hcont.continuousAt.eventually (Ioi_mem_nhds hh)
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy'
    exact hy.trans_le (local_floor f hx hy')
  · intro a ha
    let R := reached f (fun _=>a)
    have hu : IsOpen Rᶜ := (reached_closed f continuous_const).isOpen_compl
    have hn : x∈Rᶜ := fun h=>ha.not_ge ((reach_bound_iff f hx _).mp h)
    have hh : ∀ᶠ y in 𝓝 x,y∈Rᶜ := hu.mem_nhds hn
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hy'
    exact lt_of_not_ge (fun h=>hy ((reach_bound_iff f hy' _).mpr h))

end
end ConfidenceBalls.Contact.Peak.Upper
