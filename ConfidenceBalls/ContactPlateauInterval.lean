module

public import ConfidenceBalls.ContactPlateauCompact

/-! The global maximizing lengths of the mixed program form one
attained closed interval on each label. Both endpoints satisfy the
certified, outward-rounded enclosures in the manuscript. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set
open scoped Matrix Topology

noncomputable section

def centralLength (f : Bool) : ℝ := if f then 2.73 else 2.53

theorem central_inside (f : Bool) : centralLength f∈Icc (Diagnostic.innerLength f false) (Diagnostic.innerLength f true) := by
  cases f <;> constructor <;> norm_num [centralLength,Diagnostic.innerLength]

theorem inner_nonneg (f : Bool) : 0≤Diagnostic.innerLength f false := by cases f <;> norm_num [Diagnostic.innerLength]
theorem outer_nonneg (f : Bool) : 0≤Diagnostic.outerLength f false := by cases f <;> norm_num [Diagnostic.outerLength]

theorem peak_iff (f : Bool) {c : ℝ} (hc : 0≤c) :
    c∈peakLengths f ↔ ∃ z∈candidates,objective z=freePeak ∧ allowed f (diagnostic z.1) (c^2) := by
  let a := fun H => nominalCost H (Diagnostic.coord f) (c^2)≤1
  constructor
  · rintro ⟨_,he⟩
    have hn : (mixedValues a).Nonempty := by
      by_contra h
      change sSup (mixedValues a)=freePeak at he
      rw [Set.not_nonempty_iff_eq_empty.mp h,Real.sSup_empty] at he
      exact peak_lower.not_ge (by norm_num [←he,certifiedLevel])
    have hm := (compact_shell f (sq_nonneg c)).sSup_mem hn
    change shellValue f (c^2)∈mixedValues a at hm
    rw [he,mixed_image] at hm
    obtain ⟨z,⟨hz,ha⟩,hval⟩ := hm
    exact ⟨z,hz,hval,(allowed_iff f ((closedFacePositive hz.1).submatrix (Fin.succ_injective 2)) (sq_nonneg c)).mpr ha⟩
  · rintro ⟨z,hz,hval,ha⟩
    have hmem : freePeak∈mixedValues a := by
      rw [mixed_image]
      exact ⟨z,⟨hz,(allowed_iff f ((closedFacePositive hz.1).submatrix (Fin.succ_injective 2)) (sq_nonneg c)).mp ha⟩,hval⟩
    exact ⟨hc,le_antisymm (csSup_le_csSup (mixed_bounded _) ⟨_,hmem⟩ (included_values (fun _ _=>trivial)))
      (le_csSup (mixed_bounded a) hmem)⟩

theorem compact_peaks (f : Bool) : IsCompact (peakLengths f) := by
  let _ : CompactSpace candidates := isCompact_iff_compactSpace.mp compact_candidates
  let Z := candidates×ℝ
  let S : Set Z := (univ ×ˢ Icc (Diagnostic.outerLength f false) (Diagnostic.outerLength f true)) ∩
    {z | objective z.1.val=freePeak} ∩ {z | allowed f (diagnostic z.1.val.1) (z.2^2)}
  have hobj : Continuous (fun z : Z => objective z.1.val) := continuous_objective.domRestrict.comp continuous_fst
  have hdiag : Continuous (fun z : Z => diagnostic z.1.val.1) := by
    change Continuous (fun z : candidates×ℝ => diagnostic z.1.val.1)
    unfold diagnostic Matrix.submatrix;fun_prop
  have hs : IsCompact S := ((isCompact_univ.prod isCompact_Icc).inter_right (isClosed_eq hobj continuous_const)).inter_right
    (allowed_closed hdiag (continuous_snd.pow 2) f)
  have he : Prod.snd '' S=peakLengths f := by
    ext c
    constructor
    · rintro ⟨⟨z,x⟩,⟨⟨⟨_,hx⟩,ho⟩,ha⟩,rfl⟩
      exact (peak_iff f ((outer_nonneg f).trans hx.1)).mpr ⟨z.val,z.property,ho,ha⟩
    · intro hc
      obtain ⟨z,hz,ho,ha⟩ := (peak_iff f hc.1).mp hc
      have hh := (peak_enclosure f).2 hc
      exact ⟨(⟨z,hz⟩,c),⟨⟨⟨mem_univ _,hh.1.le,hh.2.le⟩,ho⟩,ha⟩,rfl⟩
  rw [←he]
  exact hs.image continuous_snd

theorem allowed_between {f : Bool} {H : M2} {x y z : ℝ} (hx : allowed f H x) (hz : allowed f H z)
    (h : y∈Icc x z) : allowed f H y := by
  intro W
  have hx' := hx W
  have hz' := hz W
  by_cases hs : 0≤Diagnostic.slope W.val f
  · unfold Diagnostic.plane at hz' ⊢
    linarith only [hz',mul_le_mul_of_nonneg_right h.2 hs]
  · unfold Diagnostic.plane at hx' ⊢
    linarith only [hx',mul_le_mul_of_nonpos_right h.1 (le_of_not_ge hs)]

private theorem central_accepted (f : Bool) {z : Candidate} (hz : z∈candidates) (hv : objective z=freePeak) :
    allowed f (diagnostic z.1) ((centralLength f)^2) := by
  obtain ⟨hs,ht,same,hp⟩ := hz
  have hb := diagnostic_box hs ht same hp (show certifiedLevel<objective z by rw [hv];exact peak_lower)
  have hf := (closedFacePositive hs).submatrix (Fin.succ_injective 2)
  have hi := central_inside f
  exact (allowed_iff f hf (sq_nonneg _)).mpr (accepted_inside hf hb f
    ⟨pow_le_pow_left₀ (inner_nonneg f) hi.1 2,pow_le_pow_left₀ ((inner_nonneg f).trans hi.1) hi.2 2⟩).le

theorem connected_peaks (f : Bool) : OrdConnected (peakLengths f) := by
  constructor
  intro x hx z hz y hy
  have hy₀ : 0≤y := hx.1.trans hy.1
  apply (peak_iff f hy₀).mpr
  rcases le_total y (centralLength f) with h|h
  · obtain ⟨w,hw,hv,ha⟩ := (peak_iff f hx.1).mp hx
    exact ⟨w,hw,hv,allowed_between ha (central_accepted f hw hv)
      ⟨pow_le_pow_left₀ hx.1 hy.1 2,pow_le_pow_left₀ hy₀ h 2⟩⟩
  · obtain ⟨w,hw,hv,ha⟩ := (peak_iff f hz.1).mp hz
    exact ⟨w,hw,hv,allowed_between (central_accepted f hw hv) ha
      ⟨pow_le_pow_left₀ ((inner_nonneg f).trans (central_inside f).1) h 2,pow_le_pow_left₀ hy₀ hy.2 2⟩⟩

theorem plateau_interval (f : Bool) :
    ∃ a b : ℝ,peakLengths f=Icc a b ∧
      a∈Icc (Diagnostic.outerLength f false) (Diagnostic.innerLength f false) ∧
      b∈Icc (Diagnostic.innerLength f true) (Diagnostic.outerLength f true) := by
  have enc := peak_enclosure f
  have hn : (peakLengths f).Nonempty := ⟨_,enc.1 (central_inside f)⟩
  have hc := compact_peaks f
  have lo := hc.isLeast_sInf hn
  have hi := hc.isGreatest_sSup hn
  have h₀ := central_inside f
  have order := h₀.1.trans h₀.2
  exact ⟨_,_,Set.Subset.antisymm (fun _ hx=>⟨lo.2 hx,hi.2 hx⟩) ((connected_peaks f).out lo.1 hi.1),
    ⟨(enc.2 lo.1).1.le,lo.2 (enc.1 (left_mem_Icc.mpr order))⟩,
    ⟨hi.2 (enc.1 (right_mem_Icc.mpr order)),(enc.2 hi.1).2.le⟩⟩

end
end ConfidenceBalls.Contact.Peak.Upper
