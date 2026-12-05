module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Tactic

/-! Honesty and joint width, with randomized procedures and whole-space reports.
The observation law may change with the target, biases and design. -/

@[expose] public section

namespace ConfidenceBalls.Experiment

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {Θ Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
  [MeasurableSpace E]

abbrev Rule (Ω E : Type*) [MeasurableSpace Ω] [MeasurableSpace E] :=
  Kernel Ω (E × ℝ≥0∞)

def failure (θ : E) (cap : ℝ≥0∞) : Set (E × ℝ≥0∞) :=
  {u | u.2 < edist u.1 θ ∨ cap < u.2}

theorem measurable_failure [BorelSpace E] (θ : E) (cap : ℝ≥0∞) :
    MeasurableSet (failure θ cap) :=
  (measurableSet_lt measurable_snd ((continuous_id.edist continuous_const).measurable.comp
    measurable_fst)).union (measurableSet_lt measurable_const measurable_snd)

def valid (P : Θ → Measure Ω) (target : Θ → E) (κ : Rule Ω E)
    (H : Set Θ) (r δ : ℝ≥0∞) : Prop :=
  ∀ i ∈ H, (κ ∘ₘ P i) (failure (target i) r) ≤ δ

/-- The submodel is used only for the joint width. Coverage is required on all of A. -/
def feasible (P : Θ → Measure Ω) (target : Θ → E) (A H : Set Θ)
    (r δ : ℝ≥0∞) : Prop :=
  ∃ κ : Rule Ω E, IsMarkovKernel κ ∧ valid P target κ A ⊤ δ ∧ valid P target κ H r δ

def radius (P : Θ → Measure Ω) (target : Θ → E) (A H : Set Θ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {r | feasible P target A H r δ}

theorem valid_mono {P : Θ → Measure Ω} {target : Θ → E} {κ : Rule Ω E}
    {H H' : Set Θ} {r r' δ : ℝ≥0∞} (h : valid P target κ H r δ) (hH : H' ⊆ H) (hr : r ≤ r') :
    valid P target κ H' r' δ := by
  intro i hi
  apply (measure_mono (t := failure (target i) r) ?_).trans (h i (hH hi))
  intro u hu
  exact hu.imp id (lt_of_le_of_lt hr)

theorem radius_mono {P : Θ → Measure Ω} {target : Θ → E} {A A' H H' : Set Θ}
    (hA : A ⊆ A') (hH : H ⊆ H') (δ : ℝ≥0∞) :
    radius P target A H δ ≤ radius P target A' H' δ := by
  apply sInf_le_sInf
  rintro r ⟨κ, hκ, hcov, hwidth⟩
  exact ⟨κ,hκ,valid_mono hcov hA le_rfl,valid_mono hwidth hH le_rfl⟩

/-- The supremum over shells is always a lower bound for the nested problem.
Equality follows when a single honest kernel attains the widths on the shells. -/
theorem union_radius_of_common_rule {I : Type*} {P : Θ → Measure Ω} {target : Θ → E}
    {A : Set Θ} {H : I → Set Θ} {δ : ℝ≥0∞} {κ : Rule Ω E} (hκ : IsMarkovKernel κ)
    (hcov : valid P target κ A ⊤ δ)
    (hwidth : ∀ i, valid P target κ (H i) (radius P target A (H i) δ) δ) :
    radius P target A (⋃ i, H i) δ = ⨆ i, radius P target A (H i) δ := by
  apply le_antisymm
  · apply sInf_le
    refine ⟨κ,hκ,hcov,?_⟩
    rintro θ hθ
    obtain ⟨i,hi⟩ := mem_iUnion.mp hθ
    exact valid_mono (hwidth i) Subset.rfl (le_iSup (fun j => radius P target A (H j) δ) i) θ hi
  · apply iSup_le
    intro i
    exact radius_mono Subset.rfl (subset_iUnion H i) δ

/-- Same-law alternatives prevent *any* randomized rule, including rules with
an infinite radius, from attaining a cap below half the separation. -/
theorem impossible_cap {P : Θ → Measure Ω} {target : Θ → E} {A H : Set Θ}
    {i j : Θ} [IsProbabilityMeasure (P i)] (hi : i ∈ H) (hj : j ∈ A)
    (hij : P i = P j) {r δ : ℝ≥0∞} (hsep : r+r < edist (target i) (target j))
    (hδ : δ+δ < 1) : ¬feasible P target A H r δ := by
  rintro ⟨κ,hκ,hcov,hwidth⟩
  let _ : IsMarkovKernel κ := hκ
  have hs : (univ : Set (E × ℝ≥0∞)) ⊆ failure (target i) r ∪ failure (target j) ⊤ := by
    intro z _
    by_contra hn
    simp only [mem_union, failure, mem_ofPred_eq, not_or, not_lt] at hn
    have h₁ := edist_triangle (target i) z.1 (target j)
    rw [edist_comm (target i) z.1] at h₁
    exact (not_lt_of_ge ((h₁.trans (add_le_add hn.1.1 hn.2.1)).trans
      (add_le_add hn.1.2 hn.1.2))) hsep
  have h₁ := hwidth i hi
  have h₂ := hcov j hj
  rw [← hij] at h₂
  have hmass := (measure_mono (μ := κ ∘ₘ P i) hs).trans ((measure_union_le _ _).trans (add_le_add h₁ h₂))
  rw [measure_univ] at hmass
  exact (not_le_of_gt hδ) hmass

end
end ConfidenceBalls.Experiment
