module

public import ConfidenceBalls.Experiment
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Selection among three randomized balls. Both votes are evaluated on
the same data, and each eligible candidate is used only if its radius is
at most that of the current ball. The estimates may share the same data. -/

@[expose] public section

namespace ConfidenceBalls.LabelSelection

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

abbrev Ball (E : Type*) := E × ℝ≥0∞
abbrev Draw (X E : Type*) := X × Ball E × Ball E × Ball E

variable {X E : Type*} [MeasurableSpace X] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]

def shorter (eligible : Prop) [Decidable eligible] (base cand : Ball E) : Ball E :=
  if eligible ∧ cand.2≤base.2 then cand else base

def report (A B : Set X) (x : Draw X E) : Ball E := by
  classical
  exact shorter (x.1∈B) (shorter (x.1∈A) x.2.1 x.2.2.1) x.2.2.2

omit [PseudoEMetricSpace E] [BorelSpace E] in
theorem measurable_report {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) : Measurable (report (E:=E) A B) := by
  classical
  let front (x : Draw X E):=shorter (x.1∈A) x.2.1 x.2.2.1
  have comp : Measurable front := by
    unfold front shorter
    exact Measurable.ite ((measurable_fst hA).inter (measurableSet_le (show Measurable (fun x : Draw X E=>x.2.2.1.2) by fun_prop) (show Measurable (fun x : Draw X E=>x.2.1.2) by fun_prop))) (by fun_prop) (by fun_prop)
  change Measurable (fun x : Draw X E=>if x.1∈B ∧ x.2.2.2.2≤(front x).2 then x.2.2.2 else front x)
  exact Measurable.ite ((measurable_fst hB).inter (measurableSet_le (by fun_prop) (measurable_snd.comp comp))) (by fun_prop) comp

def draws (k₀ k₁ k₂ : Experiment.Rule X E) : Kernel X (Draw X E) := Kernel.id ×ₖ (k₀ ×ₖ (k₁ ×ₖ k₂))

def rule (k₀ k₁ k₂ : Experiment.Rule X E) (A B : Set X) : Experiment.Rule X E := (draws k₀ k₁ k₂).map (report A B)

omit [PseudoEMetricSpace E] [BorelSpace E] in
theorem markov_rule (k₀ k₁ k₂ : Experiment.Rule X E) [IsMarkovKernel k₀] [IsMarkovKernel k₁] [IsMarkovKernel k₂]
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) : IsMarkovKernel (rule k₀ k₁ k₂ A B) := by
  let m:=draws k₀ k₁ k₂
  have _ : IsMarkovKernel m:=inferInstanceAs (IsMarkovKernel (Kernel.id ×ₖ (k₀ ×ₖ (k₁ ×ₖ k₂))))
  exact Kernel.IsMarkovKernel.map m (measurable_report hA hB)

-- False denotes the first optional report and true denotes the second.
def selected {S : Type*} (i : Bool) (x y : S) : S := if i then y else x

omit [MeasurableSpace E] [BorelSpace E] in
private theorem covers_shorter (P : Prop) [Decidable P] (x y : Ball E) (θ : E)
    (hx : edist x.1 θ≤x.2) (hy : P→edist y.1 θ≤y.2) : edist (shorter P x y).1 θ≤(shorter P x y).2 := by
  unfold shorter;split_ifs with h
  · exact hy h.1
  · exact hx

omit [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem shorter_le (P : Prop) [Decidable P] (x y : Ball E) : (shorter P x y).2≤x.2 := by
  unfold shorter;split_ifs with h
  · exact h.2
  · rfl

omit [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem shorter_trial (P : Prop) [Decidable P] (hP : P) (x y : Ball E) : (shorter P x y).2≤y.2 := by
  unfold shorter;split_ifs with h
  · rfl
  · exact (lt_of_not_ge (fun hh=>h ⟨hP,hh⟩)).le

omit [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E] in
private theorem safe (i : Bool) (A B : Set X) (x : Draw X E) (θ : E) (r : ℝ≥0∞)
    (wrong : x.1∉selected (!i) A B)
    (cover₀ : edist x.2.1.1 θ≤x.2.1.2) (coverᵢ : edist (selected i x.2.2.1 x.2.2.2).1 θ≤(selected i x.2.2.1 x.2.2.2).2)
    (width : x.2.1.2≤r ∨ x.1∈selected i A B ∧ (selected i x.2.2.1 x.2.2.2).2≤r) :
    report A B x∉Experiment.failure θ r := by
  classical
  let front:=shorter (x.1∈A) x.2.1 x.2.2.1
  let out:=shorter (x.1∈B) front x.2.2.2
  have fb:=shorter_le (x.1∈A) x.2.1 x.2.2.1
  have ob:=shorter_le (x.1∈B) front x.2.2.2
  have hcov : edist out.1 θ≤out.2 := by
    apply covers_shorter
    · apply covers_shorter _ _ _ _ cover₀
      intro hx;cases i
      · exact coverᵢ
      · exact (wrong hx).elim
    · intro hx;cases i
      · exact (wrong hx).elim
      · exact coverᵢ
  have hwidth : out.2≤r := by
    rcases width with base|⟨eligible,candidate⟩
    · exact ob.trans (fb.trans base)
    · cases i
      · exact ob.trans ((shorter_trial _ eligible _ _).trans candidate)
      · exact (shorter_trial _ eligible _ _).trans candidate
  exact not_or.mpr ⟨not_lt.mpr hcov,not_lt.mpr hwidth⟩

private theorem first_law {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (k : Kernel X Y) (l : Kernel X Z) [IsMarkovKernel k] [IsMarkovKernel l] (μ : Measure X) :
    MeasurePreserving Prod.fst ((k ×ₖ l) ∘ₘ μ) (k ∘ₘ μ) :=
  ⟨measurable_fst,by rw [Measure.map_comp _ _ measurable_fst,← Kernel.fst_eq,Kernel.fst_prod]⟩

private theorem second_law {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (k : Kernel X Y) (l : Kernel X Z) [IsMarkovKernel k] [IsMarkovKernel l] (μ : Measure X) :
    MeasurePreserving Prod.snd ((k ×ₖ l) ∘ₘ μ) (l ∘ₘ μ) :=
  ⟨measurable_snd,by rw [Measure.map_comp _ _ measurable_snd,← Kernel.snd_eq,Kernel.snd_prod]⟩

theorem risk (μ : Measure X) (θ : E) (k₀ k₁ k₂ : Experiment.Rule X E)
    [IsMarkovKernel k₀] [IsMarkovKernel k₁] [IsMarkovKernel k₂] {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (i : Bool) (r : ℝ≥0∞) (useCandidate : Bool) :
    (rule k₀ k₁ k₂ A B ∘ₘ μ) (Experiment.failure θ r) ≤
      (k₀ ∘ₘ μ) (Experiment.failure θ (if useCandidate then ⊤ else r))+
      (selected i k₁ k₂ ∘ₘ μ) (Experiment.failure θ (if useCandidate then r else ⊤))+
      μ (selected (!i) A B)+(if useCandidate then μ (selected i A B)ᶜ else 0) := by
  let m:=draws k₀ k₁ k₂ ∘ₘ μ
  have hm : MeasurePreserving (fun x : Draw X E=>x.1) m μ:=by
    have hh:=first_law (Kernel.id (α:=X)) (k₀ ×ₖ (k₁ ×ₖ k₂)) μ
    rw [Measure.id_comp] at hh
    exact hh
  have hr:=second_law (Kernel.id (α:=X)) (k₀ ×ₖ (k₁ ×ₖ k₂)) μ
  have hbase : MeasurePreserving (fun x : Draw X E=>x.2.1) m (k₀ ∘ₘ μ):=(first_law k₀ (k₁ ×ₖ k₂) μ).comp hr
  have htail:=(second_law k₀ (k₁ ×ₖ k₂) μ).comp hr
  have htrial : MeasurePreserving (fun x : Draw X E=>selected i x.2.2.1 x.2.2.2) m (selected i k₁ k₂ ∘ₘ μ):=by
    cases i
    · exact (first_law k₁ k₂ μ).comp htail
    · exact (second_law k₁ k₂ μ).comp htail
  have hme (i : Bool) : MeasurableSet (selected i A B):=by cases i;exact hA;exact hB
  let T:=Experiment.failure θ (if useCandidate then r else ⊤)
  let C:=Experiment.failure θ (if useCandidate then ⊤ else r)
  let W:=selected (!i) A B
  let V:=if useCandidate then (selected i A B)ᶜ else ∅
  have hV : MeasurableSet V:=by cases useCandidate;exact MeasurableSet.empty;exact (hme _).compl
  let f₀:=(fun x : Draw X E=>x.2.1) ⁻¹' C
  let f₁:=(fun x : Draw X E=>selected i x.2.2.1 x.2.2.2) ⁻¹' T
  let f₂:=(fun x : Draw X E=>x.1) ⁻¹' W
  let f₃:=(fun x : Draw X E=>x.1) ⁻¹' V
  have hbad : (report A B) ⁻¹' Experiment.failure θ r⊆((f₀∪f₁)∪f₂)∪f₃ := by
    intro x hx
    by_contra hn
    simp only [mem_union,not_or] at hn
    have h₀:=not_or.mp hn.1.1.1
    have h₁:=not_or.mp hn.1.1.2
    exact safe i A B x θ r hn.1.2 (le_of_not_gt h₀.1) (le_of_not_gt h₁.1) (by
      cases useCandidate
      · exact Or.inl (le_of_not_gt h₀.2)
      · exact Or.inr ⟨not_not.mp hn.2,le_of_not_gt h₁.2⟩) hx
  have hw:=hm.measure_preimage (hme (!i)).nullMeasurableSet
  have hv:=hm.measure_preimage hV.nullMeasurableSet
  have h₀ : m f₀=(k₀ ∘ₘ μ) C:=hbase.measure_preimage (Experiment.measurable_failure θ _).nullMeasurableSet
  have h₁ : m f₁=(selected i k₁ k₂ ∘ₘ μ) T:=htrial.measure_preimage (Experiment.measurable_failure θ _).nullMeasurableSet
  have endV : μ V=(if useCandidate then μ (selected i A B)ᶜ else 0) := by cases useCandidate;simp [V];rfl
  change ((draws k₀ k₁ k₂).map (report A B) ∘ₘ μ) _≤_
  rw [← Measure.map_comp _ _ (measurable_report hA hB),Measure.map_apply (measurable_report hA hB) (Experiment.measurable_failure _ _)]
  change m _≤_
  calc
    m _≤m (((f₀∪f₁)∪f₂)∪f₃):=measure_mono hbad
    _≤m f₀+m f₁+m f₂+m f₃:= (measure_union_le ..).trans (add_le_add ( (measure_union_le ..).trans (add_le_add (measure_union_le ..) le_rfl)) le_rfl)
    _= _:=by rw [show m f₀=_ from h₀,show m f₁=_ from h₁,show m f₂=_ from hw,show m f₃=_ from hv,endV]

end
end ConfidenceBalls.LabelSelection
