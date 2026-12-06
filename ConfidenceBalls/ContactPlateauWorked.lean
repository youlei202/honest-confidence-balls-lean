module

public import ConfidenceBalls.ContactPlateauInterval
public import ConfidenceBalls.ContactThresholds

/-! The two exact plateau intervals in the worked mixed program overlap.
Their union is the single plateau when precision is required on either
label. The earlier label contact lies strictly inside the other plateau. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set
open scoped Matrix Topology

noncomputable section

def commonPeakLengths := {c : ℝ | 0≤c ∧ max (shellValue true (c^2)) (shellValue false (c^2))=freePeak}

theorem shell_le_peak (f : Bool) (B : ℝ) : shellValue f B≤freePeak := by
  let a := fun H => nominalCost H (Diagnostic.coord f) B≤1
  by_cases hn : (mixedValues a).Nonempty
  · exact csSup_le_csSup (mixed_bounded _) hn (included_values (fun _ _=>trivial))
  · change sSup (mixedValues a)≤_
    rw [Set.not_nonempty_iff_eq_empty.mp hn,Real.sSup_empty]
    exact (by norm_num [certifiedLevel] : (0:ℝ)≤certifiedLevel).trans peak_lower.le

theorem common_eq_union : commonPeakLengths=peakLengths true∪peakLengths false := by
  ext c
  constructor
  · rintro ⟨hc,he⟩
    rcases le_total (shellValue true (c^2)) (shellValue false (c^2)) with h|h
    · exact Or.inr ⟨hc,(max_eq_right h).symm.trans he⟩
    · exact Or.inl ⟨hc,(max_eq_left h).symm.trans he⟩
  · rintro (⟨hc,he⟩|⟨hc,he⟩)
    · exact ⟨hc,by rw [he,max_eq_left (shell_le_peak false _)]⟩
    · exact ⟨hc,by rw [he,max_eq_right (shell_le_peak true _)]⟩

theorem worked_plateaus :
    ∃ a₁ b₁ a₂ b₂ : ℝ,
      peakLengths true=Icc a₁ b₁ ∧ peakLengths false=Icc a₂ b₂ ∧ commonPeakLengths=Icc a₂ b₁ ∧
      a₁∈Icc 2.4516 2.4816 ∧ b₁∈Icc 2.9830 3.0002 ∧
      a₂∈Icc 2.2247 2.2513 ∧ b₂∈Icc 2.8092 2.8235 ∧
      a₂<a₁ ∧ a₁<b₂ ∧ b₂<Diagnostic.contact false ∧ Diagnostic.contact false<b₁ ∧ b₁<Diagnostic.contact true := by
  obtain ⟨a₁,b₁,h₁,ha₁,hb₁⟩ := plateau_interval true
  obtain ⟨a₂,b₂,h₂,ha₂,hb₂⟩ := plateau_interval false
  change a₁∈Icc 2.4516 2.4816 at ha₁
  change b₁∈Icc 2.9830 3.0002 at hb₁
  change a₂∈Icc 2.2247 2.2513 at ha₂
  change b₂∈Icc 2.8092 2.8235 at hb₂
  have ha : a₂<a₁ := by linarith only [ha₂.2,ha₁.1]
  have hmid : a₁<b₂ := by linarith only [ha₁.2,hb₂.1]
  have hb : b₂<b₁ := by linarith only [hb₂.2,hb₁.1]
  have hc := Diagnostic.registryTwo
  have hd := Diagnostic.registryOne
  refine ⟨a₁,b₁,a₂,b₂,h₁,h₂,?_,ha₁,hb₁,ha₂,hb₂,ha,hmid,by linarith only [hb₂.2,hc.1],by linarith only [hc.2,hb₁.1],by linarith only [hb₁.2,hd.1]⟩
  rw [common_eq_union,h₁,h₂]
  ext c
  constructor
  · rintro (⟨hx,hy⟩|⟨hx,hy⟩)
    · exact ⟨ha.le.trans hx,hy⟩
    · exact ⟨hx,hy.trans hb.le⟩
  · rintro ⟨hx,hy⟩
    rcases le_total a₁ c with h|h
    · exact Or.inl ⟨h,hy⟩
    · exact Or.inr ⟨hx,h.trans hmid.le⟩

end
end ConfidenceBalls.Contact.Peak.Upper
