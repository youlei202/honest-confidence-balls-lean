module

public import ConfidenceBalls.GaussianAnchorResidual

/-! Integrated coverage error under the tilted joint Gaussian is the
conditional coverage term in the simultaneous reflection inequality. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory TraceGaussian TraceExperiment LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ρ κ : Type*} [Fintype ρ] [Fintype κ] [DecidableEq κ]

def regressionWeight (w : κ → ℝ) : Matrix Unit κ ℝ := fun _ => w

omit [DecidableEq κ] in
theorem regression_data (w : κ→ℝ) (D : ρ→κ→ℝ) (e : ρ→Unit→ℝ) :
    anchorData (fun r => Sum.elim (e r+regressionWeight w *ᵥ D r) (D r))=
      (displacement (Matrix.of D) w +residualData e, Matrix.of D) := by
  apply Prod.ext
  · ext r
    change e r ()+w ⬝ᵥ D r = D r ⬝ᵥ w+e r ()
    rw [dotProduct_comm,add_comm]
  · rfl

theorem regression_miss {V : Matrix Unit Unit ℝ} {H : Matrix κ κ ℝ} (hV : V.PosSemidef)
    (hH : H.PosSemidef) (w : κ→ℝ) (k : Experiment.Rule (Matrix ρ κ ℝ) (E ρ)) [IsMarkovKernel k] :
    (∫⁻ D : Matrix ρ κ ℝ,∫⁻ g, k D (Experiment.failure (-(displacement D w+g)) ⊤)
      ∂residualLaw ρ V ∂rows ρ H) =
      ∫⁻ X,failAt k ⊤ (anchorData X) ∂rows ρ (regressionCov V H (regressionWeight w)) := by
  have hp := (regression_rows (ρ := ρ) hV hH (regressionWeight w)).comp
    (Measure.measurePreserving_swap (μ := rows ρ H) (ν := rows ρ V))
  have hf : Measurable (fun X : ρ→Unit ⊕ κ→ℝ => failAt k ⊤ (anchorData X)) :=
    (measurable_failAt k ⊤).comp measurable_anchorData
  rw [← hp.map_eq,lintegral_map hf hp.measurable,lintegral_prod]
  swap
  · exact (hf.comp hp.measurable).aemeasurable
  apply lintegral_congr
  intro D
  have hm : Measurable (fun g : E ρ => k D (Experiment.failure (-(displacement D w+g)) ⊤)) :=
    (measurable_failAt k ⊤).comp (show Measurable (fun g : E ρ => (displacement D w+g,D)) by fun_prop)
  rw [residualLaw,lintegral_map hm measurable_residualData]
  apply lintegral_congr
  intro e
  change _=failAt k ⊤ (anchorData (fun r => Sum.elim (e r+regressionWeight w *ᵥ D r) (D r)))
  rw [regression_data]
  rfl

end
end ConfidenceBalls.MultiGaussian
