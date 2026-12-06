module

public import ConfidenceBalls.SingleLowerTranslation
public import ConfidenceBalls.LowerBounds

/-! Conditional reflection under an isotropic Gaussian tilt. The kernel
receives only the diagnostic and can randomize both its center and radius. -/

@[expose] public section

namespace ConfidenceBalls.SingleLower

open Set Metric MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- From a diagnostic and an independent residual to the anchor error
and the diagnostic. -/
def residualPair (s : ℝ) (z : E × E) : E × E := (s • z.1 + z.2, z.1)

@[fun_prop] theorem measurable_residualPair (s : ℝ) : Measurable (@residualPair E _ _ s) := by
  unfold residualPair
  fun_prop

def altRef (s : ℝ) (qD qG : Measure E) := (qD.prod qG).map (residualPair s)

instance (s : ℝ) (qD qG : Measure E) [IsProbabilityMeasure qD] [IsProbabilityMeasure qG] :
    IsProbabilityMeasure (altRef s qD qG) := by
  unfold altRef
  exact (Measure.isProbabilityMeasure_map_iff (measurable_residualPair s).aemeasurable).mpr inferInstance

private theorem fixed_diagnostic_reflection (gLaw : Measure E) [IsProbabilityMeasure gLaw]
    (hsym : MeasurePreserving (fun z : E => -z) gLaw gLaw)
    (reports : Measure (Report E)) [IsProbabilityMeasure reports] (m : E) {r : ℝ} (hr : 0 ≤ r) :
    gLaw {g | r < ‖g‖} ≤ reports {p | ENNReal.ofReal r < p.2} +
      2 * ∫⁻ g, reports (Experiment.failure (-(m+g)) ⊤) ∂gLaw := by
  let μ := gLaw.prod reports
  let gap := {g : E | r < ‖g‖} ×ˢ (univ : Set (Report E))
  let W := (univ : Set E) ×ˢ {p : Report E | ENNReal.ofReal r < p.2}
  let M := {z : E × Report E | z.2.2 < edist z.2.1 (-(m+z.1))}
  have hM : MeasurableSet M := measurableSet_lt (by fun_prop) (by fun_prop)
  have heq : μ M = ∫⁻ g, reports (Experiment.failure (-(m+g)) ⊤) ∂gLaw := by
    rw [show μ=gLaw.prod reports from rfl, Measure.prod_apply hM]
    apply lintegral_congr
    intro g
    congr 1
    ext p
    simp [M,Experiment.failure]
  have hpair : ∀ z ∈ gap \ W, z ∈ M ∨ (-z.1,z.2) ∈ M := by
    rintro ⟨g,p⟩ ⟨hg,hw⟩
    have hg' : r < ‖g‖ := hg.1
    have hw' : p.2 ≤ ENNReal.ofReal r := le_of_not_gt fun h => hw ⟨trivial,h⟩
    have hdis (x : E) : edist p.1 (-(m+x)) = ENNReal.ofReal ‖x+(p.1+m)‖ := by
      rw [edist_dist,dist_eq_norm]
      congr 2
      abel
    obtain h | h := LowerBounds.reflected_norm_miss g (p.1+m) r hg'
    · left
      exact hw'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mpr h) |>.trans_eq (hdis g).symm
    · right
      have hh : ‖-g+(p.1+m)‖ = ‖g-(p.1+m)‖ := by
        rw [← norm_neg (g-(p.1+m))]
        congr 1
        abel
      rw [← hh] at h
      exact hw'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mpr h) |>.trans_eq (hdis (-g)).symm
  have href : μ (gap \ W) ≤ 2*μ M :=
    LowerBounds.reflection_mass μ (hsym.prod (MeasurePreserving.id reports)) hM hpair
  have hsub : gap ⊆ W ∪ (gap \ W) := fun z hz => by
    by_cases hw : z ∈ W
    · exact Or.inl hw
    · exact Or.inr ⟨hz,hw⟩
  have h := (measure_mono (μ := μ) hsub).trans ((measure_union_le _ _).trans (add_le_add_right href _))
  simpa [gap,W,μ,heq] using h

/-- Under the common tilted diagnostic, large residuals force wide reports
or actual coverage failures. The estimate holds at finite dimension. -/
theorem conditional_reflection (qD qG : Measure E)
    [IsProbabilityMeasure qD] [IsProbabilityMeasure qG]
    (hsym : MeasurePreserving (fun z : E => -z) qG qG)
    (s : ℝ) (κ : Experiment.Rule E E) [IsMarkovKernel κ] {r : ℝ} (hr : 0 ≤ r) :
    qG {g | r < ‖g‖} ≤ (∫⁻ d, wide κ (ENNReal.ofReal r) d ∂qD) +
      2 * offsetRisk (altRef s qD qG) κ ⊤ := by
  let f (z : E × E) := κ z.2 (Experiment.failure (-z.1) ⊤)
  have hf : Measurable f := by
    let k : Kernel (E × E) (Report E) := κ.comap Prod.snd measurable_snd
    exact Kernel.measurable_kernel_prodMk_left (κ := k)
      (show MeasurableSet {z : (E × E) × Report E | z.2 ∈ Experiment.failure (-z.1.1) ⊤} by
        change MeasurableSet ({z : (E × E) × Report E | z.2.2 < edist z.2.1 (-z.1.1)} ∪
          {z : (E × E) × Report E | ⊤ < z.2.2})
        exact (measurableSet_lt (by fun_prop) (by fun_prop)).union (measurableSet_lt measurable_const (by fun_prop)))
  have hm := hf.comp (measurable_residualPair s)
  have hi : offsetRisk (altRef s qD qG) κ ⊤ =
      ∫⁻ d, ∫⁻ g, κ d (Experiment.failure (-(s•d+g)) ⊤) ∂qG ∂qD := by
    change (∫⁻ z, f z ∂(qD.prod qG).map (residualPair s)) = _
    rw [lintegral_map hf (measurable_residualPair s)]
    exact lintegral_prod _ hm.aemeasurable
  have h := lintegral_mono (μ := qD) fun d => fixed_diagnostic_reflection qG hsym (κ d) (s•d) hr
  rw [lintegral_const,measure_univ,mul_one] at h
  have hi' : Measurable (fun d : E => ∫⁻ g, κ d (Experiment.failure (-(s•d+g)) ⊤) ∂qG) := hm.lintegral_prod_right'
  rw [hi,← lintegral_const_mul 2 hi',← lintegral_add_left (measurable_wide κ _)]
  exact h

end
end ConfidenceBalls.SingleLower
