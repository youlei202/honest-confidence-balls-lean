module

public import ConfidenceBalls.Experiment
public import ConfidenceBalls.LowerReconstruction

/-! Equality of the honest joint-width objective under a sufficient statistic,
and its finite-sample specialization to the ordinary Gaussian sample mean. -/

@[expose] public section

namespace ConfidenceBalls.Sufficiency

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {State Full Summary Decision : Type*}
  [MeasurableSpace Full] [MeasurableSpace Summary]
  [PseudoMetricSpace Decision] [MeasurableSpace Decision]

/-- Every feasible randomized ball in a simulated experiment pulls back
to a ball with exactly the same coverage and joint width probabilities. -/
theorem feasible_of_simulation (P : State → Measure Full) (Q : State → Measure Summary)
    (simulate : Kernel Summary Full) [IsMarkovKernel simulate]
    (he : ∀ i, simulate ∘ₘ Q i = P i) (target : State → Decision) (A J : Set State)
    {r δ : ℝ≥0∞} (h : Experiment.feasible P target A J r δ) :
    Experiment.feasible Q target A J r δ := by
  obtain ⟨κ,hκ,hcov,hwidth⟩ := h
  let _ : IsMarkovKernel κ := hκ
  refine ⟨κ ∘ₖ simulate,inferInstance,?_,?_⟩
  · intro i hi
    simpa only [← Measure.comp_assoc,he] using hcov i hi
  · intro i hi
    simpa only [← Measure.comp_assoc,he] using hwidth i hi

theorem radius_eq (P : State → Measure Full) (Q : State → Measure Summary)
    (compress : Kernel Full Summary) [IsMarkovKernel compress]
    (reconstruct : Kernel Summary Full) [IsMarkovKernel reconstruct]
    (hQ : ∀ i, compress ∘ₘ P i = Q i) (hP : ∀ i, reconstruct ∘ₘ Q i = P i)
    (target : State → Decision) (A J : Set State) (δ : ℝ≥0∞) :
    Experiment.radius P target A J δ = Experiment.radius Q target A J δ := by
  unfold Experiment.radius
  apply congrArg sInf
  ext r
  exact ⟨feasible_of_simulation P Q reconstruct hP target A J,
    feasible_of_simulation Q P compress hQ target A J⟩

open ConfidenceBalls.Transfer

variable {I V : Type*} [Fintype I] [Nonempty I] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [Nonempty I] in
private theorem mean_measurable : Measurable (sampleMean : Rows I V → V) := by
  unfold sampleMean
  fun_prop

omit [Nonempty I] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
private theorem repeat_measurable : Measurable (repeatRow : V → Rows I V) := by
  unfold repeatRow
  fun_prop

/-- At every sample size and confidence level the minimax radius from all
iid whitened Gaussian rows equals the radius from their ordinary vector
mean, for every target, honesty family and nominal family. -/
theorem iid_gaussian_mean (μ : State → V) (target : State → Decision)
    (A J : Set State) (δ : ℝ≥0∞) :
    let full := fun i => (stdGaussian (Rows I V)).map (repeatRow (μ i) + ·)
    Experiment.radius full target A J δ =
      Experiment.radius (fun i => (full i).map sampleMean) target A J δ := by
  dsimp only
  apply radius_eq _ _ (Kernel.deterministic sampleMean mean_measurable)
    (restoreProjection (repeatedMeans I V) ∘ₖ Kernel.deterministic repeatRow repeat_measurable)
  · intro i
    exact Measure.deterministic_comp_eq_map _
  · intro i
    rw [← Measure.comp_assoc,Measure.deterministic_comp_eq_map,Measure.map_map repeat_measurable mean_measurable]
    exact restore_sample_mean (μ i)

end
end ConfidenceBalls.Sufficiency
