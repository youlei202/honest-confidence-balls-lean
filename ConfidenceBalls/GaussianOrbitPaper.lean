module

public import ConfidenceBalls.GaussianOrbitUnion

/-! Theorem 5 for the trusted observation and whitened diagnostics. Nominal
bias Grams may be singular, unbounded, or depend on sample size. The
reported radius is in the original measurement units. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem paper_orbits (d : ℕ→ℕ) (L N : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1) :
    (∀B : Matrix ι ι ℝ,B.PosSemidef→IsGreatest (configurationValues G τ B) (configurationValue G τ B)) ∧
    (∀ ε>0, ∀ᶠ n in atTop, ∀B : Matrix ι ι ℝ,B.PosSemidef →
      |N n*(configurationRadius (d n) (L n) ((N n)⁻¹•G) ((N n)⁻¹•B)).toReal^2/L n-configurationValue G τ B|≤ε) ∧
    (∀ ε>0, ∀ᶠ n in atTop, ∀J : Set (Matrix ι ι ℝ),(∀B∈J,B.PosSemidef) →
      |N n*(unionOrbitRadius (d n) (L n) (N n) G J).toReal^2/L n-unionOrbitValue G τ J|≤ε) ∧
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) ι) (E (Fin (d n))),
      (∀n,IsMarkovKernel (k n)) ∧ ∀ ε>0, ∀ᶠ n in atTop,
        Experiment.valid (model ((N n)⁻¹•G)) Prod.fst (k n) Set.univ ⊤ (SingleLower.ee (-L n)) ∧
        ∀B : Matrix ι ι ℝ, Experiment.valid (model ((N n)⁻¹•G)) Prod.fst (k n)
          (Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) ((N n)⁻¹•B))
          (ENNReal.ofReal (√((N n)⁻¹)*√(L n*(configurationValue G τ B+ε)))) (SingleLower.ee (-L n)) := by
  refine ⟨fun _ hB=>attained_configuration hG hwhite hτ hB,?_,
    fun _ hε=>uniform_orbit_unions d L N hτ hL hv hN hG hwhite hε,
    physical_configuration_rule d L N hτ hL hv hN hG hwhite⟩
  intro ε hε
  filter_upwards [uniform_configuration_profile d L hτ hL hv hG hwhite hε] with n hn
  intro B hB
  rw [normalized_orbit_precision _ hG.posSemidef (hN n)]
  exact hn B hB

end
end ConfidenceBalls.MultiFace
