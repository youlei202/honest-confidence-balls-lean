module

public import ConfidenceBalls.SingleLowerReflection

/-! A finite-sample converse for an unrestricted Gaussian location parameter
with an independent auxiliary observation at the nominal state. The proof
only uses symmetry of the centered noise and applies to randomized balls. -/

@[expose] public section

namespace ConfidenceBalls.TraceEnvelope

open MeasureTheory ProbabilityTheory Set SingleLower
open scoped ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]

theorem location_tail (haar : Measure E) [haar.IsAddHaarMeasure] (q d : Measure E)
    [IsProbabilityMeasure q] [IsProbabilityMeasure d]
    (hs : MeasurePreserving (fun x : E => -x) q q)
    (κ : Experiment.Rule (E × E) E) [IsMarkovKernel κ] {r : ℝ} (hr : 0 ≤ r)
    {δ η : ℝ≥0∞} (hη : 0 < η)
    (hwidth : ∀ θ : E, (κ ∘ₘ ((q.map (θ+·)).prod d))
      (Experiment.failure θ (ENNReal.ofReal r)) ≤ δ) :
    q {g | r<‖g‖} ≤ 3*(2*δ+η) := by
  let P := altRef 0 d q
  let decode (p : E × E) := (p.1,p.2-p.1)
  have hdecode : Measurable decode := by unfold decode; fun_prop
  let lift := Kernel.deterministic decode hdecode
  let κ' := κ ∘ₖ lift
  have hfirst : P.map Prod.fst=q := by
    rw [show P=altRef 0 d q from rfl,altRef,Measure.map_map measurable_fst (measurable_residualPair _)]
    simp [Function.comp_def,residualPair]
  have hsecond : P.map Prod.snd=d := by
    rw [show P=altRef 0 d q from rfl,altRef,Measure.map_map measurable_snd (measurable_residualPair _)]
    exact (measurePreserving_fst (μ := d) (ν := q)).map_eq
  have hm (θ : E) : lift ∘ₘ (P.map (observed θ)) = (q.map (θ+·)).prod d := by
    rw [show lift = Kernel.deterministic decode hdecode from rfl,Measure.deterministic_comp_eq_map,
      show P = altRef 0 d q from rfl,altRef,Measure.map_map (measurable_observed θ) (measurable_residualPair _),
      Measure.map_map hdecode ((measurable_observed θ).comp (measurable_residualPair _))]
    conv_rhs => rw [← (Measure.map_id (μ := d)),Measure.map_prod_map _ _ (by fun_prop) measurable_id,
      ← Measure.prod_swap (μ := d) (ν := q),Measure.map_map (by fun_prop) measurable_swap]
    congr 1
    funext p
    simp [Function.comp_def,decode,observed,residualPair]
    rfl
  have hw (θ : E) : (κ' ∘ₘ P.map (observed θ)) (Experiment.failure θ (ENNReal.ofReal r)) ≤ δ := by
    dsimp only [κ']
    rw [← Measure.comp_assoc,hm]
    exact hwidth θ
  let full (p : E × E) := P.map (observed p.1)
  have hf : Experiment.feasible full Prod.fst univ (Prod.snd ⁻¹' ({0} : Set E))
      (ENNReal.ofReal r) δ := by
    refine ⟨κ',inferInstance,?_,fun p _ => hw p.1⟩
    intro p _
    apply (measure_mono ?_).trans (hw p.1)
    intro z hz
    exact Or.inl (hz.resolve_right (not_lt_of_ge le_top))
  obtain ⟨k,hk,hc,hw'⟩ := exists_offset_of_feasible haar q (fun _ : E => P)
    (fun _ => hfirst) ({0} : Set E) hη hf
  let _ := hk
  have hcheap := hw' 0 (mem_singleton _)
  rw [hsecond] at hcheap
  have href := conditional_reflection d q hs 0 k hr
  apply href.trans
  calc
    _ ≤ (2*δ+η)+2*(2*δ+η) := add_le_add hcheap (mul_le_mul_right (hc 0) _)
    _ = _ := by ring

end
end ConfidenceBalls.TraceEnvelope
