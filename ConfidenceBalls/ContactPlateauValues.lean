module

public import ConfidenceBalls.ContactPlateauInner
public import ConfidenceBalls.ContactPlateauOuter

/-! The tabulated inner lengths attain the very same unrestricted
variational maximum at every intervening length. At or beyond either
outer length every value is strictly suboptimal. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set
open scoped Matrix

noncomputable section

def freePeak := sSup (mixedValues (fun _ => True))
def shellValue (f : Bool) (B : ℝ) := sSup (mixedValues (fun H => nominalCost H (Diagnostic.coord f) B≤1))
def peakLengths (f : Bool) := {c : ℝ | 0≤c ∧ shellValue f (c^2)=freePeak}

theorem mixed_bounded (a : M2→Prop) : BddAbove (mixedValues a) := by
  refine ⟨2153209613/10^9,?_⟩
  rintro _ ⟨S,V,p,hs,hv,same,_,hp,rfl⟩
  exact continuousPeakUpper hs hv same hp

theorem included_values {a b : M2→Prop} (h : ∀H,a H→b H) : mixedValues a⊆mixedValues b := by
  rintro z ⟨S,V,p,hs,hv,same,ha,hp,hz⟩
  exact ⟨S,V,p,hs,hv,same,h _ ha,hp,hz⟩

theorem peak_lower : certifiedLevel<freePeak := (mixedPeakBracket (fun _=>True) trivial).1

theorem at_witness {a : M2→Prop} (h : a (diagnostic S₁)) :
    Fiber.value (diagnostic S₁) (p • anchor S₁+(1-p) • anchor S₂)∈mixedValues a := by
  obtain ⟨T,ht,hst,h₁⟩ := faceOneFeasible
  obtain ⟨Z,hz,hsz,h₂⟩ := faceTwoFeasible
  exact ⟨S₁,S₂,p,⟨T,ht,hst.posSemidef,h₁.le⟩,⟨Z,hz,hsz.posSemidef,h₂.le⟩,sameDiagnostic,h,by constructor <;> norm_num [p],rfl⟩

theorem box_of_witness : PeakBox (diagnostic S₁) := by
  obtain ⟨T,ht,hst,h₁⟩ := faceOneFeasible
  obtain ⟨Z,hz,hsz,h₂⟩ := faceTwoFeasible
  exact diagnostic_box ⟨T,ht,hst.posSemidef,h₁.le⟩ ⟨Z,hz,hsz.posSemidef,h₂.le⟩
    sameDiagnostic (by constructor <;> norm_num [p]) mixtureSchur

theorem accepted_inside {H : M2} (hH : H.PosDef) (h : PeakBox H) (f : Bool) {B : ℝ}
    (hB : B∈Icc ((Diagnostic.innerLength f false)^2) ((Diagnostic.innerLength f true)^2)) :
    nominalCost H (Diagnostic.coord f) B<1 := by
  obtain ⟨W,hw,rfl⟩ := Diagnostic.matrixCoversAll hH
  rw [← Diagnostic.nominalAgrees]
  exact Diagnostic.box_inner h hw f hB

theorem excluded_outside {H : M2} (hH : H.PosDef) (h : PeakBox H) (f : Bool) {B : ℝ} (hb : 0≤B)
    (hB : B≤(Diagnostic.outerLength f false)^2 ∨ (Diagnostic.outerLength f true)^2≤B) :
    1<nominalCost H (Diagnostic.coord f) B := by
  obtain ⟨W,hw,rfl⟩ := Diagnostic.matrixCoversAll hH
  rw [← Diagnostic.nominalAgrees]
  exact Diagnostic.box_outer h hw f hb hB

theorem inner_peak (f : Bool) {B : ℝ} (hB : B∈Icc ((Diagnostic.innerLength f false)^2) ((Diagnostic.innerLength f true)^2)) :
    shellValue f B=freePeak := by
  let a := fun H => nominalCost H (Diagnostic.coord f) B≤1
  have hw := at_witness (a := a) (accepted_inside ((feasiblePositive faceOneFeasible).submatrix (Fin.succ_injective 2)) box_of_witness f hB).le
  have hfree := at_witness (a := fun _=>True) trivial
  have hn : (mixedValues a).Nonempty := ⟨_,hw⟩
  apply le_antisymm (csSup_le_csSup (mixed_bounded _) hn (included_values (fun _ _=>trivial))) (csSup_le ⟨_,hfree⟩ _)
  rintro z ⟨S,V,t,hs,hv,same,_,hp,rfl⟩
  by_cases near : certifiedLevel<Fiber.value (diagnostic S) (t • anchor S+(1-t) • anchor V)
  · have hh := accepted_inside ((closedFacePositive hs).submatrix (Fin.succ_injective 2)) (diagnostic_box hs hv same hp near) f hB
    exact le_csSup (mixed_bounded a) ⟨S,V,t,hs,hv,same,hh.le,hp,rfl⟩
  · exact (le_of_not_gt near).trans (mixtureSchur.le.trans (le_csSup (mixed_bounded a) hw))

theorem outer_gap (f : Bool) {B : ℝ} (hb : 0≤B)
    (hB : B≤(Diagnostic.outerLength f false)^2 ∨ (Diagnostic.outerLength f true)^2≤B) :
    shellValue f B≤certifiedLevel := by
  let a := fun H => nominalCost H (Diagnostic.coord f) B≤1
  change sSup (mixedValues a)≤_
  by_cases hn : (mixedValues a).Nonempty
  · apply csSup_le hn
    rintro z ⟨S,V,t,hs,hv,same,ha,hp,rfl⟩
    by_contra! h
    exact (excluded_outside ((closedFacePositive hs).submatrix (Fin.succ_injective 2)) (diagnostic_box hs hv same hp h) f hb hB).not_ge ha
  · rw [Set.not_nonempty_iff_eq_empty.mp hn,Real.sSup_empty]
    norm_num [certifiedLevel]

theorem peak_enclosure (f : Bool) :
    Icc (Diagnostic.innerLength f false) (Diagnostic.innerLength f true)⊆peakLengths f ∧
    peakLengths f⊆Ioo (Diagnostic.outerLength f false) (Diagnostic.outerLength f true) := by
  have hi : 0≤Diagnostic.innerLength f false := by cases f <;> norm_num [Diagnostic.innerLength]
  have ho : 0≤Diagnostic.outerLength f true := by cases f <;> norm_num [Diagnostic.outerLength]
  constructor
  · intro c hc
    exact ⟨hi.trans hc.1,inner_peak f ⟨pow_le_pow_left₀ hi hc.1 _,pow_le_pow_left₀ (hi.trans hc.1) hc.2 _⟩⟩
  · rintro c ⟨hc,he⟩
    constructor
    · by_contra! h
      exact peak_lower.not_ge (he ▸ outer_gap f (sq_nonneg c) (Or.inl (pow_le_pow_left₀ hc h 2)))
    · by_contra! h
      exact peak_lower.not_ge (he ▸ outer_gap f (sq_nonneg c) (Or.inr (pow_le_pow_left₀ ho h 2)))

end
end ConfidenceBalls.Contact.Peak.Upper
