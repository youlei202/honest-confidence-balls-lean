module

public import ConfidenceBalls.GaussianFaceStudyFiber

/-! Theorem 4 for the original study observations. The auxiliary indices
exclude the trusted study, which is present in every model. The maximization
ranges over the convex hull of feasible Grams of the original studies. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem paper_faces (d : ℕ→ℕ) (L N : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) {cut : ℝ}
    (hc : ∀j,Radial.upperRadius τ 0 3*diffCov G (some j) (some j)≤cut) :
    (∀J : Finset ι, (∃A∈F,A⊆J) →
      IsGreatest (studyValues G F J τ cut) (sharp (diffCov G) F J τ cut) ∧
      Tendsto (fun n=>N n*(originalRadius G (N n) F J (d n) (L n)).toReal^2/L n)
        atTop (𝓝 (sharp (diffCov G) F J τ cut)) ∧
      ∀cut', (∀j,Radial.upperRadius τ 0 3*diffCov G (some j) (some j)≤cut') →
        sharp (diffCov G) F J τ cut=sharp (diffCov G) F J τ cut') ∧
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) ι) (E (Fin (d n))),
      (∀n,IsMarkovKernel (k n)) ∧ ∀ ε>0, ∀ᶠ n in atTop,
        Experiment.valid (original ((N n)⁻¹•G)) Prod.fst (k n) (coverage F) ⊤ (SingleLower.ee (-L n)) ∧
        ∀ J : Finset ι, (∃A∈F,A⊆J) → Experiment.valid (original ((N n)⁻¹•G)) Prod.fst (k n) (nominal J)
          (ENNReal.ofReal (√(L n*(sharp (diffCov G) F J τ cut+ε)/(N n)))) (SingleLower.ee (-L n)) := by
  have hD : (diffCov G).PosDef:=congruence_posDef hG (delta_injective (ι := ι))
  have hs (j : ι):=paper_cut hτ (hD.diag_pos (i := some j)) (hc j)
  refine ⟨?_,common_original_rule d L N hτ hL hv hN hG F hs⟩
  intro J hJ
  rw [← exact_study_values hG F J hτ]
  refine ⟨attained_sharp hD F J hJ hτ hc,original_radius_limit d L N hτ hL hv hN hG F J hJ hs,?_⟩
  intro cut' hc'
  exact cutoff_independent d L hτ hL hv hD F J hJ hs (fun j=>paper_cut hτ (hD.diag_pos (i := some j)) (hc' j))

end
end ConfidenceBalls.MultiFace
