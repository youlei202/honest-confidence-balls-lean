module

public import ConfidenceBalls.TraceAveraging

/-! Translation averaging for a union of reliability faces. The anchor
has a common marginal throughout the permitted biases. The same
diagnostic rule controls coverage on the entire union and width on the
chosen nominal class. -/

@[expose] public section

namespace ConfidenceBalls.TraceExperiment

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
  [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]

theorem reliability_offset (u : E) (hu : u≠0) (haar : Measure E) [haar.IsAddHaarMeasure]
    (ν : Measure E) [IsProbabilityMeasure ν] (P : F → Measure (E × F)) [∀ b, IsProbabilityMeasure (P b)]
    (hmarg : ∀ b, (P b).map Prod.fst=ν) (A H : Set F) (hA : A.Nonempty) (hH : H⊆A)
    {r δ η : ℝ≥0∞} (hη : 0<η)
    (h : Experiment.feasible (fun s : E × F => (P s.2).map (shifted s.1)) Prod.fst
      (Prod.snd ⁻¹' A) (Prod.snd ⁻¹' H) r δ) :
    ∃ k : Experiment.Rule F E, IsMarkovKernel k ∧
      (∀ b∈A, ∫⁻ x, failAt k ⊤ x ∂P b ≤ 2*δ+η) ∧
      (∀ b∈H, ∫⁻ d, wideAt k r d ∂(P b).map Prod.snd ≤ 2*δ+η) := by
  classical
  obtain ⟨b₀,h₀⟩ := hA
  let sel (b : F) := if b∈A then b else b₀
  have hs (b : F) : sel b∈A := by dsimp [sel];split <;> assumption
  have hi {b : F} (hb : b∈A) : sel b=b := by simp [sel,hb]
  obtain ⟨t,ht,hcov,hw⟩ := h
  have h' : Experiment.feasible (fun s : E × F => (P (sel s.2)).map (shifted s.1))
      Prod.fst univ (Prod.snd ⁻¹' H) r δ := by
    refine ⟨t,ht,fun s _ => hcov (s.1,sel s.2) (hs s.2),?_⟩
    intro s hh
    change s.2∈H at hh
    simp only [hi (hH hh)]
    exact hw s hh
  let Pa (b : F) := P (sel b)
  let _ (b : F) : IsProbabilityMeasure (Pa b) := inferInstanceAs (IsProbabilityMeasure (P (sel b)))
  obtain ⟨k,hk,hc,hw'⟩ := arbitrary_diagnostic_offset u hu haar ν Pa (fun b => hmarg (sel b)) H hη h'
  exact ⟨k,hk,fun b hb => by simpa only [Pa,hi hb] using hc b,
    fun b hb => by simpa only [Pa,hi (hH hb)] using hw' b hb⟩

end
end ConfidenceBalls.TraceExperiment
