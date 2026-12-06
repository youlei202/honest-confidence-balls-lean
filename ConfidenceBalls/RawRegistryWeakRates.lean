module

public import ConfidenceBalls.RawRegistryOrdinaryIID

/-! The two original sample-size conditions for the ordinary and nested
profiles with a compact unknown registry covariance family. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

theorem unknown_exponential_weak (d n : ℕ→ℕ) (L : ℕ→ℝ) {τ K lo top : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hn : ∀t,0<n t) (hlo : 0<lo) (htop : 0≤top)
    (hg : Tendsto (fun t=>L t/(n t:ℝ)) atTop (𝓝 0))
    (C : Set (Full (Fin 2))) (hC : IsCompact C) (hPD : ∀Γ∈C,Γ.PosDef) (i j : Fin 2) (hij : i≠j)
    (family : (t : ℕ)→Set (StudyDesign (d t))) (p₀ : (t : ℕ)→family t) (hshape : ∀t,∀p : family t,BoundedStudy p.val lo top)
    (hfamily : ∀t,∀p : family t,block p.val∈C) (hGaussian : ∀t,ExponentialRow (stdGaussian (V (d t*3))) K) :
    FamilyResult (ordinaryGoal d L τ) d n L τ (fun _ P=>ExponentialRow P K) family i j := by
  obtain ⟨hd,D,hD,hd'⟩:=registry_dimensions d L hτ hL hv
  obtain ⟨η,l,hη,hr,hcal⟩:=original_exponential_weak.{0,0} (K:=K) hD hlo htop hL (Eventually.of_forall hn) hd hd' hg
  exact unknown_ordinary d n L l η hτ hL hv hr hη hn C hC hPD family p₀ hfamily hlo hshape i j hij _ hGaussian hcal


theorem unknown_polynomial_weak (d n : ℕ→ℕ) (L : ℕ→ℝ) {τ ν K lo top : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hn : ∀t,0<n t) (hν : 0<ν) (hK : 0≤K) (hlo : 0<lo) (htop : 0≤top)
    (hx : Tendsto (fun t=>L t/(n t:ℝ)) atTop (𝓝 0))
    (hg : Tendsto (fun t=>L t*((d t*3:ℕ):ℝ)^(1+1/ν)/(n t:ℝ)) atTop (𝓝 0))
    (C : Set (Full (Fin 2))) (hC : IsCompact C) (hPD : ∀Γ∈C,Γ.PosDef) (i j : Fin 2) (hij : i≠j)
    (family : (t : ℕ)→Set (StudyDesign (d t))) (p₀ : (t : ℕ)→family t) (hshape : ∀t,∀p : family t,BoundedStudy p.val lo top)
    (hfamily : ∀t,∀p : family t,block p.val∈C) (hGaussian : ∀t,PolynomialRow (stdGaussian (V (d t*3))) (2+ν) K) :
    FamilyResult (ordinaryGoal d L τ) d n L τ (fun _ P=>PolynomialRow P (2+ν) K) family i j := by
  obtain ⟨hd,D,hD,hd'⟩:=registry_dimensions d L hτ hL hv
  obtain ⟨η,l,hη,hr,hcal⟩:=original_polynomial_weak.{0,0} (K:=K) hD hν hK hlo htop hL (Eventually.of_forall hn) hd hd' hx hg
  exact unknown_ordinary d n L l η hτ hL hv hr hη hn C hC hPD family p₀ hfamily hlo hshape i j hij _ hGaussian hcal

end
end ConfidenceBalls.Raw.Registry
