module

public import ConfidenceBalls.WorkedCurve

/-! Continuity and jumps of the label-specific and common minimax
profiles. The earlier label contact lies in the interior of the other
label's maximizing interval. -/

@[expose] public section

namespace ConfidenceBalls.Worked

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection MultiFace Contact
open scoped ENNReal Topology

noncomputable section

theorem curve_left (f : Bool) :
    Tendsto (curve f) (𝓝[<] (Diagnostic.contact f)) (𝓝 (mixed f (Diagnostic.contact f))) := by
  let t:=Diagnostic.contact f
  have hc:=mixed_continuous f t ⟨(contact_pos f).le,le_rfl⟩
  have hl : 𝓝[<] t≤𝓝[Icc 0 t] t:=by
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (contact_pos f)),self_mem_nhdsWithin (s:=Iio t)] with x hx hy
    exact ⟨le_of_lt hx,le_of_lt hy⟩
  apply (hc.tendsto.mono_left hl).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Iio t)] with x hx
  exact (ite_eq_left (show x<Diagnostic.contact f from hx)).symm

theorem curve_right (f : Bool) :
    ContinuousWithinAt (curve f) (Ici (Diagnostic.contact f)) (Diagnostic.contact f) := by
  apply (pure_continuous_length f).continuousWithinAt.congr_of_eventuallyEq_of_mem _ (le_refl _)
  filter_upwards [self_mem_nhdsWithin (s:=Ici (Diagnostic.contact f))] with x hx
  exact ite_eq_right (not_lt.mpr hx)

theorem jump (f : Bool) : curve f (Diagnostic.contact f)<mixed f (Diagnostic.contact f) := by
  rw [curve,ite_eq_right (lt_irrefl _)]
  exact (pure_below f _).trans_lt ((by norm_num : (0.751:ℝ)<1.28).trans_le (Peak.Upper.at_contact_height f))

theorem curve_regular (f : Bool) {c : ℝ} (hc : 0≤c) (ht : c≠Diagnostic.contact f) :
    ContinuousWithinAt (curve f) (Ici 0) c := by
  rcases ht.lt_or_gt with lo|hi
  · have hh:=mixed_continuous f c ⟨hc,lo.le⟩
    have hfilter : 𝓝[Ici 0] c≤𝓝[Icc 0 (Diagnostic.contact f)] c:=by
      apply le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
      filter_upwards [self_mem_nhdsWithin (s:=Ici (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds lo)] with x hx h'
      exact ⟨hx,le_of_lt h'⟩
    rw [ContinuousWithinAt,curve,ite_eq_left lo]
    apply (hh.tendsto.mono_left hfilter).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds lo)] with x hx
    exact (ite_eq_left (show x<Diagnostic.contact f from hx)).symm
  · apply (pure_continuous_length f).continuousWithinAt.congr_of_eventuallyEq_of_mem _ hc
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hi)] with x hx
    exact ite_eq_right (not_lt.mpr (le_of_lt hx))

theorem curve_phases (f : Bool) :
    MonotoneOn (curve f) (Icc 0 (Peak.Upper.centralLength f)) ∧
    AntitoneOn (curve f) (Ico (Peak.Upper.centralLength f) (Diagnostic.contact f)) ∧
    StrictMonoOn (curve f) (Ici (Diagnostic.contact f)) := by
  obtain ⟨h₁,h₂⟩:=Peak.Upper.precontact_monotonic f
  have ht:=(Peak.Upper.center_before_contact f).2
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy hxy
    rw [curve,ite_eq_left (hx.2.trans_lt ht),curve,ite_eq_left (hy.2.trans_lt ht)]
    exact h₁ hx hy hxy
  · intro x hx y hy hxy
    rw [curve,ite_eq_left hy.2,curve,ite_eq_left hx.2]
    exact h₂ hx hy hxy
  · intro x hx y hy hxy
    rw [curve,ite_eq_right (not_lt.mpr hx),curve,ite_eq_right (not_lt.mpr hy)]
    exact pure_strict_length f ((contact_pos f).le.trans hx) ((contact_pos f).le.trans hy) hxy

theorem curve_tends_to_pair (f : Bool) {c : ℕ→ℝ} (h : Tendsto c atTop atTop) :
    Tendsto (fun n=>curve f (c n)) atTop
      (𝓝 (Radial.upperRadius 1 0 1*Gram.value (design study (freeFace (Diagnostic.coord f))))) := by
  apply (pure_limit f h).congr'
  filter_upwards [h.eventually_ge_atTop (Diagnostic.contact f)] with n hn
  exact (ite_eq_right (not_lt.mpr hn)).symm

private theorem peak_threshold (f : Bool) {c : ℝ} (hc : c∈Peak.Upper.peakLengths f) : c<Diagnostic.contact f := by
  obtain ⟨a,b,e,g,he,hu,_,_,_,_,_,_,_,hg,_,hb⟩:=Peak.Upper.worked_plateaus
  cases f
  · rw [hu] at hc;exact hc.2.trans_lt hg
  · rw [he] at hc;exact hc.2.trans_lt hb

theorem curve_maximizers (f : Bool) : maximizers (curve f)=Peak.Upper.peakLengths f := by
  ext c
  constructor
  · rintro ⟨hc,hh⟩
    by_cases h : c<Diagnostic.contact f
    · exact ⟨hc,(ite_eq_left h : curve f c=mixed f c).symm.trans hh⟩
    · rw [curve,ite_eq_right h] at hh
      have hcap:=pure_below f c
      have hp:=Peak.Upper.peak_lower
      rw [hh] at hcap
      norm_num [Peak.certifiedLevel] at hp
      linarith
  · intro hc
    exact ⟨hc.1,(ite_eq_left (peak_threshold f hc) : curve f c=mixed f c).trans hc.2⟩

theorem common_maximizers : maximizers common=Peak.Upper.commonPeakLengths := by
  rw [Peak.Upper.common_eq_union,←curve_maximizers,←curve_maximizers]
  ext c
  simp only [maximizers,mem_ofPred_eq,mem_union,common]
  constructor
  · rintro ⟨hc,hh⟩
    rcases le_total (curve true c) (curve false c) with h|h
    · exact Or.inr ⟨hc,(max_eq_right h).symm.trans hh⟩
    · exact Or.inl ⟨hc,(max_eq_left h).symm.trans hh⟩
  · rintro (⟨hc,he⟩|⟨hc,he⟩)
    · exact ⟨hc,by rw [he,max_eq_left (curve_below_peak false hc)]⟩
    · exact ⟨hc,by rw [he,max_eq_right (curve_below_peak true hc)]⟩

end
end ConfidenceBalls.Worked
