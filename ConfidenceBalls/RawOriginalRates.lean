module

public import ConfidenceBalls.RawProfile

/-! The four sample-size regimes realized by honest randomized balls
on the original rows. The covariance pilot and center pilot are
charged to the given sample, and the same rule attains all its bands. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

private theorem poly_bands {d n : ℕ} (hd : 0<d) {L ν K lo top T₀ T e l : ℝ}
    (H : UnknownPolyAt d n L ν K lo top T₀ T e)
    (hrows : covRows (polyBeta ν) (shapeMoment (2+ν) K top) T₀ L+centerRows (d*3) L≤n)
    (hb : ENNReal.ofReal (exp e)*ENNReal.ofReal (exp (-l))+ENNReal.ofReal (exp (-2*L))+ENNReal.ofReal (exp (-5*L))≤
      ENNReal.ofReal (exp (-L))) :
    OriginalBands d n (fun P => PolynomialRow P (2+ν) K) lo top (shapeSlack (polyBeta ν) (shapeMoment (2+ν) K top) T₀ lo) L l := by
  apply original_bands _ (δ := covError (polyBeta ν) (shapeMoment (2+ν) K top) T₀) _ hb
  intro family p₀ k hK
  exact common_poly_rule (⟨0,hd⟩ : Fin d) H hrows family p₀ k

private theorem exp_bands {d n : ℕ} (hd : 0<d) {L K lo top T₀ e l : ℝ}
    (H : UnknownExpAt d n L K lo top T₀ e)
    (hrows : covRows 1 (shapeMoment 4 (expFourth K) top) T₀ L≤n)
    (hb : ENNReal.ofReal (exp e)*ENNReal.ofReal (exp (-l))+ENNReal.ofReal (exp (-2*L))+ENNReal.ofReal (exp (-5*L))≤
      ENNReal.ofReal (exp (-L))) :
    OriginalBands d n (fun P => ExponentialRow P K) lo top (shapeSlack 1 (shapeMoment 4 (expFourth K) top) T₀ lo) L l := by
  apply original_bands _ (δ := covError 1 (shapeMoment 4 (expFourth K) top) T₀) _ hb
  intro family p₀ k hK
  exact common_exp_rule (⟨0,hd⟩ : Fin d) H hrows family p₀ k

theorem original_polynomial_weak {d n : ℕ→ℕ} {L : ℕ→ℝ} {D ν K lo top : ℝ} (hD : 0≤D) (hν : 0<ν) (hK : 0≤K)
    (hlo : 0<lo) (htop : 0≤top) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop,0<n i) (hd₀ : ∀ᶠ i in atTop,0<d i)
    (hd : ∀ᶠ i in atTop,((d i*3:ℕ):ℝ)≤D*L i) (hx : Tendsto (fun i => L i/(n i:ℝ)) atTop (𝓝 0))
    (hg : Tendsto (fun i => L i*((d i*3:ℕ):ℝ)^(1+1/ν)/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ η l : ℕ→ℝ, Tendsto η atTop (𝓝 0) ∧ Tendsto (fun i => l i/L i) atTop (𝓝 1) ∧
      ∀ᶠ i in atTop,OriginalBands (d i) (n i) (fun P => PolynomialRow P (2+ν) K) lo top (η i) (L i) (l i) := by
  obtain ⟨T₀,T,e,he,hη,H⟩ := scheduled_polynomial_weak hD hν hK hlo htop hL hn hd₀ hd hx hg
  refine ⟨_,_,hη,weakLevel_ratio hL he,?_⟩
  filter_upwards [hd₀,H,hL.eventually_ge_atTop (log 4)] with i hdi hi hl
  exact poly_bands hdi hi.1 hi.2 (weak_budget hl)

theorem original_polynomial_contact {d n : ℕ→ℕ} {L : ℕ→ℝ} {D ν K lo top : ℝ} (hD : 0≤D) (hν : 0<ν) (hK : 0≤K)
    (hlo : 0<lo) (htop : 0≤top) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop,0<n i) (hd₀ : ∀ᶠ i in atTop,0<d i)
    (hd : ∀ᶠ i in atTop,((d i*3:ℕ):ℝ)≤D*L i)
    (hg : Tendsto (fun i => (L i)^(10+11/ν)/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ η : ℕ→ℝ, Tendsto (fun i => L i*η i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop,OriginalBands (d i) (n i) (fun P => PolynomialRow P (2+ν) K) lo top (η i) (L i) (L i+log 4) := by
  obtain ⟨T₀,T,e,he,hη,H⟩ := scheduled_polynomial_contact hD hν hK hlo htop hL hn hd₀ hd hg
  refine ⟨_,hη,?_⟩
  filter_upwards [hd₀,H,hL.eventually_ge_atTop (log 4),he.eventually_le_const (log_pos (by norm_num : (1:ℝ)<2))] with i hdi hi hl herr
  exact poly_bands hdi hi.1 hi.2 (contact_budget hl herr)

theorem original_exponential_weak {d n : ℕ→ℕ} {L : ℕ→ℝ} {D K lo top : ℝ} (hD : 0≤D)
    (hlo : 0<lo) (htop : 0≤top) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop,0<n i)
    (hd₀ : ∀ᶠ i in atTop,0<d i) (hd : ∀ᶠ i in atTop,((d i*3:ℕ):ℝ)≤D*L i) (hg : Tendsto (fun i => L i/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ η l : ℕ→ℝ, Tendsto η atTop (𝓝 0) ∧ Tendsto (fun i => l i/L i) atTop (𝓝 1) ∧
      ∀ᶠ i in atTop,OriginalBands (d i) (n i) (fun P => ExponentialRow P K) lo top (η i) (L i) (l i) := by
  obtain ⟨T₀,e,he,hη,H⟩ := scheduled_exponential_weak hD hlo htop hL hn hd hg
  refine ⟨_,_,hη,weakLevel_ratio hL he,?_⟩
  filter_upwards [hd₀,H,hL.eventually_ge_atTop (log 4)] with i hdi hi hl
  exact exp_bands hdi hi.1 hi.2 (weak_budget hl)

theorem original_exponential_contact {d n : ℕ→ℕ} {L : ℕ→ℝ} {D K lo top : ℝ} (hD : 0≤D)
    (hlo : 0<lo) (htop : 0≤top) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop,0<n i)
    (hd₀ : ∀ᶠ i in atTop,0<d i) (hd : ∀ᶠ i in atTop,((d i*3:ℕ):ℝ)≤D*L i) (hg : Tendsto (fun i => (L i)^9/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ η : ℕ→ℝ, Tendsto (fun i => L i*η i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop,OriginalBands (d i) (n i) (fun P => ExponentialRow P K) lo top (η i) (L i) (L i+log 4) := by
  obtain ⟨T₀,e,he,hη,H⟩ := scheduled_exponential_contact hD hlo htop hL hn hd hg
  refine ⟨_,hη,?_⟩
  filter_upwards [hd₀,H,hL.eventually_ge_atTop (log 4),he.eventually_le_const (log_pos (by norm_num : (1:ℝ)<2))] with i hdi hi hl herr
  exact exp_bands hdi hi.1 hi.2 (contact_budget hl herr)

end
end ConfidenceBalls.Raw
