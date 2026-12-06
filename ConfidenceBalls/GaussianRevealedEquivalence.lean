module

public import ConfidenceBalls.GaussianRevealedState
public import ConfidenceBalls.GaussianLabelMinimax

/-! The exact finite-sample confidence experiment on a revealed face is
equivalent to one scalar diagnostic per row. Both maps preserve the target,
the entire honesty family, and each bias sphere for joint coverage and width. -/

@[expose] public section

namespace ConfidenceBalls.Revealed

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection MultiFace GaussianMeanReduction Contact
open scoped ENNReal

noncomputable section

variable {σ : Type*} [Fintype σ]

def extraction (G : Full (Fin 2)) (i : Fin 2) : Kernel (Data σ (Fin 2)) (Data σ Unit) :=
  Kernel.deterministic (color (readout G (basis G i))) (measurable_color _)

instance (G : Full (Fin 2)) (i : Fin 2) : IsMarkovKernel (extraction (σ:=σ) G i) := by
  unfold extraction;infer_instance

theorem extract_state {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) (s : State σ Unit) :
    extraction G i ∘ₘ model G (liftState (freeScale G i) i s)=model (reduced G i) s := by
  rw [extraction,Measure.deterministic_comp_eq_map]
  unfold model
  rw [← lift_mean G i s]
  exact (extract_law hG (basis_positive hG i) _).map_eq

theorem simulate_state {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) (s : State σ Unit) :
    simulator G (basis G i) ∘ₘ model (reduced G i) s=model G (liftState (freeScale G i) i s) := by
  unfold model
  rw [← lift_mean G i s]
  exact simulate_law hG (basis_positive hG i) _

def liftedRule (G : Full (Fin 2)) (i : Fin 2) (K : Experiment.Rule (Data σ Unit) (E σ)) :=
  K ∘ₖ extraction G i

instance (G : Full (Fin 2)) (i : Fin 2) (K : Experiment.Rule (Data σ Unit) (E σ)) [IsMarkovKernel K] :
    IsMarkovKernel (liftedRule G i K) := by unfold liftedRule;infer_instance

theorem lifted_cover {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) (K : Experiment.Rule (Data σ Unit) (E σ))
    (c δ : ℝ≥0∞) (h : Experiment.valid (model (reduced G i)) Prod.fst K Set.univ c δ) :
    Experiment.valid (model G) Prod.fst (liftedRule G i K) (coverage {freeFace i}) c δ := by
  rw [singleton_cover]
  intro s hs
  let x:=scalarState (freeScale G i) i s
  have he : liftState (freeScale G i) i x=s:=lift_surjective (freeScale_pos hG i).ne' i s hs
  have hh:=h x (mem_univ _)
  rw [← extract_state hG i x,he,Measure.comp_assoc] at hh
  exact hh

theorem lifted_width {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) (K : Experiment.Rule (Data σ Unit) (E σ))
    (L b : ℝ) (c δ : ℝ≥0∞) (h : Experiment.valid (model (reduced G i)) Prod.fst K
      (Prod.snd ⁻¹' physicalOrbit σ L (oneGram (b/(freeScale G i)^2))) c δ) :
    Experiment.valid (model G) Prod.fst (liftedRule G i K)
      (nominal (freeFace i)∩Prod.snd ⁻¹' physicalOrbit σ L (spike b (registry i))) c δ := by
  rintro s ⟨hs,ho⟩
  let x:=scalarState (freeScale G i) i s
  have he : liftState (freeScale G i) i x=s:=lift_surjective (freeScale_pos hG i).ne' i s hs
  have hm:=(lift_orbit (freeScale_pos hG i).ne' i x L b).mp (he.symm ▸ ho)
  have hh:=h x hm
  rw [← extract_state hG i x,he,Measure.comp_assoc] at hh
  exact hh

theorem feasible_iff {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) (L b : ℝ) (r δ : ℝ≥0∞) :
    Experiment.feasible (model (σ:=σ) G) Prod.fst (coverage {freeFace i})
      (nominal (freeFace i)∩Prod.snd ⁻¹' physicalOrbit σ L (spike b (registry i))) r δ ↔
    Experiment.feasible (model (reduced G i)) Prod.fst Set.univ
      (Prod.snd ⁻¹' physicalOrbit σ L (oneGram (b/(freeScale G i)^2))) r δ := by
  constructor
  · rintro ⟨K,hK,hcov,hw⟩
    let _:=hK
    let sim:=simulator (σ:=σ) G (basis G i)
    let k:=K ∘ₖ sim
    have risk (s : State σ Unit) (c : ℝ≥0∞) :
        (k ∘ₘ model (reduced G i) s) (Experiment.failure s.1 c)=
        (K ∘ₘ model G (liftState (freeScale G i) i s)) (Experiment.failure (liftState (freeScale G i) i s).1 c) := by
      dsimp only [k,sim];rw [← Measure.comp_assoc,simulate_state hG i s];rfl
    refine ⟨k,inferInstanceAs (IsMarkovKernel (K ∘ₖ simulator G (basis G i))),?_,?_⟩
    · intro s _;rw [risk];exact hcov _ ⟨_,Finset.mem_singleton_self _,lift_reliable _ _ _⟩
    · intro s hs;rw [risk];exact hw _ ⟨lift_reliable _ _ _,(lift_orbit (freeScale_pos hG i).ne' i s L b).mpr hs⟩
  · rintro ⟨k,hk,hcov,hw⟩
    let _:=hk
    exact ⟨liftedRule G i k,inferInstance,lifted_cover hG i k _ δ hcov,lifted_width hG i k L b r δ hw⟩

theorem known_radius (d : ℕ) {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) (L b : ℝ) :
    labelRadius d L G {freeFace i} (freeFace i) (spike b (registry i))=
      configurationRadius d L (reduced G i) (oneGram (b/(freeScale G i)^2)) := by
  unfold labelRadius configurationRadius Experiment.radius
  congr 1;ext r;exact feasible_iff hG i L b r _

end
end ConfidenceBalls.Revealed
