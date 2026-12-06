module

public import ConfidenceBalls.WorkedShape

/-! The common minimax curve loses continuity only at the larger
identification threshold. The earlier threshold lies inside its plateau. -/

@[expose] public section

namespace ConfidenceBalls.Worked

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection MultiFace Contact
open scoped ENNReal Topology

noncomputable section

theorem ordered_contacts : Diagnostic.contact false<Diagnostic.contact true:=by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,he,hl⟩:=Peak.Upper.worked_plateaus
  exact he.trans hl

theorem common_local_early : common =ᶠ[𝓝 (Diagnostic.contact false)] fun _=>Peak.Upper.freePeak := by
  obtain ⟨a,b,e,g,_,_,hp,_,_,_,_,he,ha,hg,hb,_⟩:=Peak.Upper.worked_plateaus
  have hl:=he.trans (ha.trans hg)
  filter_upwards [Ioo_mem_nhds hl hb] with c hc
  have hm : c∈maximizers common:=by rw [common_maximizers,hp];exact ⟨hc.1.le,hc.2.le⟩
  exact hm.2

theorem common_regular {c : ℝ} (hc : 0≤c) (ht : c≠Diagnostic.contact true) :
    ContinuousWithinAt common (Ici 0) c := by
  by_cases h : c=Diagnostic.contact false
  · subst c
    have hh:=common_local_early
    exact continuousAt_const.continuousWithinAt.congr_of_eventuallyEq
      (hh.filter_mono nhdsWithin_le_nhds) hh.eq_of_nhds
  · exact (curve_regular true hc ht).max (curve_regular false hc h)

theorem common_left : Tendsto common (𝓝[<] (Diagnostic.contact true)) (𝓝 (mixed true (Diagnostic.contact true))) := by
  let c:=Diagnostic.contact true
  apply (curve_left true).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Iio c),mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ordered_contacts)] with x hx hy
  have lt' : x<Diagnostic.contact true:=hx
  have gt' : Diagnostic.contact false<x:=hy
  have h0:=(contact_pos false).le.trans gt'.le
  have hl:=mixed_above true h0 lt'.le
  have ht:=pure_below false x
  change curve true x=max (curve true x) (curve false x)
  rw [curve,ite_eq_left lt',curve,ite_eq_right gt'.not_gt,max_eq_left]
  linarith only [ht,hl]

theorem common_right : ContinuousWithinAt common (Ici (Diagnostic.contact true)) (Diagnostic.contact true) := by
  apply (curve_right true).max
  apply (pure_continuous_length false).continuousWithinAt.congr_of_eventuallyEq_of_mem _ (le_refl _)
  filter_upwards [self_mem_nhdsWithin (s:=Ici (Diagnostic.contact true))] with x hx
  exact ite_eq_right (not_lt.mpr (ordered_contacts.le.trans hx))

theorem common_jump : common (Diagnostic.contact true)<mixed true (Diagnostic.contact true) := by
  have hu : common (Diagnostic.contact true)≤0.751:=by
    rw [common,curve,ite_eq_right (lt_irrefl _),curve,ite_eq_right ordered_contacts.not_gt]
    exact max_le (pure_below _ _) (pure_below _ _)
  exact hu.trans_lt ((by norm_num : (0.751:ℝ)<1.28).trans_le (Peak.Upper.at_contact_height true))

theorem common_plateau :
    ∃ a₁ b₁ a₂ b₂ : ℝ,
      maximizers (curve true)=Icc a₁ b₁ ∧ maximizers (curve false)=Icc a₂ b₂ ∧ maximizers common=Icc a₂ b₁ ∧
      a₁∈Icc 2.4516 2.4816 ∧ b₁∈Icc 2.9830 3.0002 ∧ a₂∈Icc 2.2247 2.2513 ∧ b₂∈Icc 2.8092 2.8235 ∧
      a₂<a₁ ∧ a₁<b₂ ∧ b₂<Diagnostic.contact false ∧ Diagnostic.contact false<b₁ ∧ b₁<Diagnostic.contact true := by
  simpa only [curve_maximizers,common_maximizers] using Peak.Upper.worked_plateaus

theorem common_height : Peak.Upper.freePeak∈Ioc (2.153172433:ℝ) 2.153209613 := by
  have h:=Peak.Upper.mixedPeakBracket (fun _=>True) trivial
  norm_num [Peak.Upper.freePeak,mem_Ioc] at h ⊢
  exact h

end
end ConfidenceBalls.Worked
