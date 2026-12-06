module

public import ConfidenceBalls.SingleLowerReflection
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Location averaging with an arbitrary standard Borel diagnostic. Only the
anchor is translated and its loss uses its original Euclidean norm. -/

@[expose] public section

namespace ConfidenceBalls.TraceExperiment

open MeasureTheory ProbabilityTheory Set SingleLower
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
  [MeasurableSpace F]

def shifted (θ : E) (x : E × F) := (θ+x.1,x.2)

def failAt (k : Experiment.Rule F E) (r : ℝ≥0∞) (x : E × F) :=
  k x.2 (Experiment.failure (-x.1) r)

def wideAt (k : Experiment.Rule F E) (r : ℝ≥0∞) (d : F) := k d {p | r<p.2}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
@[fun_prop] theorem measurable_failAt (k : Experiment.Rule F E) [IsMarkovKernel k] (r : ℝ≥0∞) :
    Measurable (failAt k r) := by
  let c : Kernel (E × F) (Report E) := k.comap Prod.snd measurable_snd
  exact Kernel.measurable_kernel_prodMk_left (κ := c)
    (show MeasurableSet {z : (E × F) × Report E | z.2 ∈ Experiment.failure (-z.1.1) r} by
      change MeasurableSet ({z : (E × F) × Report E | z.2.2 < edist z.2.1 (-z.1.1)} ∪
        {z : (E × F) × Report E | r < z.2.2})
      exact (measurableSet_lt (by fun_prop) (by fun_prop)).union
        (measurableSet_lt measurable_const (by fun_prop)))

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [BorelSpace E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E] in
@[fun_prop] theorem measurable_wideAt (k : Experiment.Rule F E) (r : ℝ≥0∞) : Measurable (wideAt k r) :=
  k.measurable_coe (measurableSet_lt measurable_const measurable_snd)

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] in
theorem diagnostic_encoding [StandardBorelSpace F] [Nonempty F] (u : E) (hu : u≠0) :
    ∃ (enc : F → E) (dec : E → F), Measurable enc ∧ Measurable dec ∧ Function.LeftInverse dec enc := by
  let e := measurableEmbedding_embeddingReal F
  refine ⟨fun d => embeddingReal F d • u,fun z => e.invFun (⟪u,z⟫/‖u‖^2),by fun_prop,?_,?_⟩
  · exact e.measurable_invFun.comp (by fun_prop)
  · intro d
    change e.invFun (⟪u,embeddingReal F d • u⟫/‖u‖^2)=d
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu))]
    exact e.leftInverse_invFun d

/-- A uniformly valid rule supplies an offset rule of the diagnostic alone.
The same offset rule satisfies both inequalities for the entire parameter family. -/
theorem arbitrary_diagnostic_offset [StandardBorelSpace F] [Nonempty F]
    (unit : E) (hunit : unit≠0) (haar : Measure E) [haar.IsAddHaarMeasure]
    (ν : Measure E) [IsProbabilityMeasure ν] (P : F → Measure (E × F)) [∀ b, IsProbabilityMeasure (P b)]
    (hmarg : ∀ b, (P b).map Prod.fst=ν) (H : Set F) {r δ η : ℝ≥0∞} (hη : 0<η)
    (h : Experiment.feasible (fun s : E × F => (P s.2).map (shifted s.1)) Prod.fst univ
      (Prod.snd ⁻¹' H) r δ) :
    ∃ k : Experiment.Rule F E, IsMarkovKernel k ∧
      (∀ b, ∫⁻ x, failAt k ⊤ x ∂P b ≤ 2*δ+η) ∧
      (∀ b∈H, ∫⁻ d, wideAt k r d ∂(P b).map Prod.snd ≤ 2*δ+η) := by
  obtain ⟨enc,dec,he,hd,hi⟩ := diagnostic_encoding (F := F) unit hunit
  let pack (x : E × F) := (x.1,enc x.2)
  let unpack (x : E × E) := (x.1,dec (x.2-x.1))
  have hp : Measurable pack := measurable_fst.prodMk (he.comp measurable_snd)
  have hu : Measurable unpack := measurable_fst.prodMk (hd.comp (measurable_snd.sub measurable_fst))
  let P' (b : E) := (P (dec b)).map pack
  let (b : E) : IsProbabilityMeasure (P' b) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have hm (b : E) : (P' b).map Prod.fst=ν := by
    change ((P _).map pack).map Prod.fst=ν
    rw [Measure.map_map measurable_fst hp]
    exact hmarg _
  have law (θ b : E) :
      Kernel.deterministic unpack hu ∘ₘ (P' b).map (observed θ) = (P (dec b)).map (shifted θ) := by
    rw [Measure.deterministic_comp_eq_map,show P' b=(P _).map pack from rfl,
      Measure.map_map (measurable_observed θ) hp,Measure.map_map hu ((measurable_observed θ).comp hp)]
    congr 1
    funext x
    simp [unpack,pack,observed,shifted,Function.comp_def,hi _]
  obtain ⟨κ,hκ,hcov,hw⟩ := h
  let _ := hκ
  let k₀ := κ ∘ₖ Kernel.deterministic unpack hu
  have hpush (θ b : E) : k₀ ∘ₘ (P' b).map (observed θ) = κ ∘ₘ (P (dec b)).map (shifted θ) := by
    rw [show k₀=κ ∘ₖ Kernel.deterministic unpack hu from rfl,← Measure.comp_assoc,law]
  have h' : Experiment.feasible (fun p : E × E => (P' p.2).map (observed p.1)) Prod.fst univ
      (Prod.snd ⁻¹' (dec ⁻¹' H)) r δ := by
    refine ⟨k₀,inferInstance,?_,?_⟩
    · intro p _
      rw [hpush]
      exact hcov (p.1,dec p.2) trivial
    · intro p hp'
      rw [hpush]
      exact hw (p.1,dec p.2) hp'
  obtain ⟨k,hk,hc,hw'⟩ := exists_offset_of_feasible haar ν P' hm (dec ⁻¹' H) hη h'
  let _ := hk
  let t := k.comap enc he
  refine ⟨t,inferInstance,?_,?_⟩
  · intro b
    have hh := hc (enc b)
    change (∫⁻ x, failAt k ⊤ x ∂(P (dec (enc b))).map pack) ≤ _ at hh
    rw [hi,lintegral_map (measurable_failAt k _) hp] at hh
    exact hh
  · intro b hb
    have hmem : enc b ∈ dec ⁻¹' H := by change dec (enc b)∈H; rwa [hi]
    have hh := hw' (enc b) hmem
    change (∫⁻ d, wideAt k r d ∂((P (dec (enc b))).map pack).map Prod.snd)≤_ at hh
    rw [hi,Measure.map_map measurable_snd hp,lintegral_map (measurable_wideAt _ _) (measurable_snd.comp hp)] at hh
    rwa [lintegral_map (measurable_wideAt _ _) measurable_snd]

end
end ConfidenceBalls.TraceExperiment
