module

public import ConfidenceBalls.RawRegistryCompactBounds
public import ConfidenceBalls.RawRegistryStrongIID

/-! Theorem 8 (manuscript label `p:raw`). The squared radius is measured
in units of L/n. The weak conclusions cover noncontact spheres, escaping
biases, and all nested classes. The strong conclusions additionally cover
bounded perturbations of contact at each design and both logarithmic
windows at the specified three-study design.

`FamilyResult` requires one honest rule on the original iid observations
for both labels, with widths evaluated at the true covariance. A singleton
covariance family gives the supplied-covariance experiment. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped Topology

noncomputable section

/-- The exponential-moment part of Theorem 8. -/
theorem paper_exponential (d n : ℕ → ℕ) (L : ℕ → ℝ) {τ K : ℝ} (hτ : 0 < τ)
    (hL : Tendsto L atTop atTop) (hd : Tendsto (fun t => (d t : ℝ)/L t) atTop (𝓝 τ))
    (hn : ∀ t, 0 < n t) (hsize : Tendsto (fun t => L t/(n t : ℝ)) atTop (𝓝 0))
    (C : Set (Full (Fin 2))) (hC : IsCompact C) (hPD : ∀ Γ ∈ C, Γ.PosDef)
    (family : (t : ℕ) → Set (StudyDesign (d t))) (p₀ : (t : ℕ) → family t)
    (hfamily : ∀ t, ∀ p : family t, block p.val ∈ C) (i j : Fin 2) (hij : i ≠ j)
    (hGaussian : ∀ t, ExponentialRow (stdGaussian (V (d t*3))) K) :
    FamilyResult (ordinaryGoal d L τ) d n L τ (fun _ P => ExponentialRow P K) family i j ∧
    (Tendsto (fun t => (L t)^9/(n t : ℝ)) atTop (𝓝 0) →
      FamilyResult (strongGoal d L τ) d n L τ (fun _ P => ExponentialRow P K) family i j) := by
  obtain ⟨lo, hlo, top, htop, bounds⟩ :=
    compact_study_bounds C hC ⟨_, hfamily 0 (p₀ 0)⟩ hPD
  have hshape t (p : family t) := bounds p.val (hfamily t p)
  refine ⟨unknown_exponential_weak d n L hτ hL hd hn hlo htop hsize C hC hPD i j hij
    family p₀ hshape hfamily hGaussian, ?_⟩
  intro hstrong
  obtain ⟨hdpos, D, hD, hdim⟩ := registry_dimensions d L hτ hL hd
  obtain ⟨η, hη, hcal⟩ := original_exponential_contact.{0,0} (K:=K) hD hlo htop hL
    (Eventually.of_forall hn) hdpos hdim hstrong
  exact unknown_strong d n L η hτ hL hd hη hn C hC hPD family p₀ hfamily hlo hshape i j hij _ hGaussian hcal

/-- The polynomial-moment part of Theorem 8, with moment order 2+ν. -/
theorem paper_polynomial (d n : ℕ → ℕ) (L : ℕ → ℝ) {τ ν K : ℝ} (hτ : 0 < τ)
    (hL : Tendsto L atTop atTop) (hd : Tendsto (fun t => (d t : ℝ)/L t) atTop (𝓝 τ))
    (hn : ∀ t, 0 < n t) (hsize : Tendsto (fun t => L t/(n t : ℝ)) atTop (𝓝 0))
    (hν : 0 < ν) (hK : 0 ≤ K)
    (C : Set (Full (Fin 2))) (hC : IsCompact C) (hPD : ∀ Γ ∈ C, Γ.PosDef)
    (family : (t : ℕ) → Set (StudyDesign (d t))) (p₀ : (t : ℕ) → family t)
    (hfamily : ∀ t, ∀ p : family t, block p.val ∈ C) (i j : Fin 2) (hij : i ≠ j)
    (hGaussian : ∀ t, PolynomialRow (stdGaussian (V (d t*3))) (2+ν) K) :
    (Tendsto (fun t => L t*((d t*3 : ℕ) : ℝ)^(1+1/ν)/(n t : ℝ)) atTop (𝓝 0) →
      FamilyResult (ordinaryGoal d L τ) d n L τ (fun _ P => PolynomialRow P (2+ν) K) family i j) ∧
    (Tendsto (fun t => (L t)^(10+11/ν)/(n t : ℝ)) atTop (𝓝 0) →
      FamilyResult (strongGoal d L τ) d n L τ (fun _ P => PolynomialRow P (2+ν) K) family i j) := by
  obtain ⟨lo, hlo, top, htop, bounds⟩ :=
    compact_study_bounds C hC ⟨_, hfamily 0 (p₀ 0)⟩ hPD
  have hshape t (p : family t) := bounds p.val (hfamily t p)
  constructor
  · intro hweak
    exact unknown_polynomial_weak d n L hτ hL hd hn hν hK hlo htop hsize hweak C hC hPD i j hij
      family p₀ hshape hfamily hGaussian
  · intro hstrong
    obtain ⟨hdpos, D, hD, hdim⟩ := registry_dimensions d L hτ hL hd
    obtain ⟨η, hη, hcal⟩ := original_polynomial_contact.{0,0} (K:=K) hD hν hK hlo htop hL
      (Eventually.of_forall hn) hdpos hdim hstrong
    exact unknown_strong d n L η hτ hL hd hη hn C hC hPD family p₀ hfamily hlo hshape i j hij _ hGaussian hcal

end
end ConfidenceBalls.Raw.Registry
