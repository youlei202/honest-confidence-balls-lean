module

public import ConfidenceBalls.GaussianHonestLower
public import ConfidenceBalls.MultiGaussianFaceModel
public import ConfidenceBalls.Sufficiency

/-! Equivalence of the two presentations of the observed face experiment.
Reliability uses the original study labels. Regression uses a distinguished
anchor coordinate and a separate diagnostic matrix. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian TraceExperiment
open scoped ENNReal Topology

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

def studyIndex (ι : Type*) : (Unit ⊕ ι) ≃ Option ι where
  toFun := Sum.elim (fun _=>none) some
  invFun := fun j=>j.elim (.inl ()) Sum.inr
  left_inv := by rintro (a|a);cases a;rfl;rfl
  right_inv := by rintro (_|a) <;> rfl

def pullStudy (G : Full ι) : Matrix (Col ι) (Col ι) ℝ := G.submatrix (studyIndex ι) (studyIndex ι)

def restoreStudy (z : E ρ × Matrix ρ ι ℝ) (r : ρ) (j : Option ι) := j.elim (z.1 r) (z.2 r)

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
@[fun_prop] theorem measurable_restoreStudy : Measurable (@restoreStudy ι ρ _) := by
  apply Measurable.of_eval;intro r;apply Measurable.of_eval;intro j
  cases j <;> simp only [restoreStudy,Option.elim_none,Option.elim_some] <;> fun_prop

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
theorem recover_actual (X : Data ρ ι) :
    restoreStudy (anchorData (columns (studyIndex ι) X))=X := by
  funext r j;cases j <;> rfl

omit [DecidableEq ρ] in
theorem restore_law {G : Full ι} (hG : G.PosSemidef) (s : State ρ ι) :
    MeasurePreserving restoreStudy (anchorLaw (pullStudy G) s.1 (Matrix.of s.2)) (model G s) := by
  have hp := observed_marginal hG (mean s.1 s.2) (studyIndex ι)
  have he : columns (studyIndex ι) (mean s.1 s.2)=anchorMean s.1 (Matrix.of s.2) := by
    funext r j;cases j with
    | inl a => cases a;rfl
    | inr i => rfl
  rw [he] at hp
  refine ⟨measurable_restoreStudy,?_⟩
  rw [anchorLaw,pullStudy,← hp.map_eq,Measure.map_map measurable_anchorData hp.measurable,
    Measure.map_map measurable_restoreStudy (measurable_anchorData.comp hp.measurable)]
  change (observed G (mean s.1 s.2)).map (fun X=>restoreStudy (anchorData (columns (studyIndex ι) X)))=_
  simp only [recover_actual,Measure.map_id']
  rfl

omit [DecidableEq ρ] in
theorem anchor_feasible {G : Full ι} (hG : G.PosSemidef) (U N : Set (Matrix ρ ι ℝ)) {r δ : ℝ≥0∞}
    (h : Experiment.feasible (model G) Prod.fst (Prod.snd ⁻¹' U) (Prod.snd ⁻¹' N) r δ) :
    Experiment.feasible (fun s : E ρ × Matrix ρ ι ℝ => anchorLaw (pullStudy G) s.1 s.2)
      Prod.fst (Prod.snd ⁻¹' U) (Prod.snd ⁻¹' N) r δ := by
  apply Sufficiency.feasible_of_simulation (model G) _ (Kernel.deterministic restoreStudy measurable_restoreStudy) _ _ _ _ h
  intro s
  rw [Measure.deterministic_comp_eq_map]
  exact (restore_law hG s).map_eq

end
end ConfidenceBalls.MultiFace
