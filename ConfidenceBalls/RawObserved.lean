module

public import ConfidenceBalls.RawExpLimit

/-! The statistic in physical units, as a function of the actual original
observations and an independent seed. Its definition does not use the true
mean. A fixed covariance square root can be any supplied linear map. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

def iidLaw {d : ℕ} (P : Measure (V d)) (n : ℕ) := Measure.pi (fun _ : Fin n => P)

def observedMean {d : ℕ} (P : Measure (V d)) (A : V d →L[ℝ] V d) (n : ℕ) (L : ℝ) :=
  ((iidLaw P n).prod (stdGaussian (V d))).map (fun w =>
    (1/(n:ℝ)) • ∑ i,w.1 i + (√(smoothingVariance (eighth (L/n)):ℝ)/√(n:ℝ)) • A w.2)

/-- The reference law is the physical Gaussian with the true mean and
covariance AAᵀ/n. -/
def physicalReference {d : ℕ} (m : V d) (A : V d →L[ℝ] V d) (n : ℕ) :=
  (stdGaussian (V d)).map (fun z => m+(1/√(n:ℝ)) • A z)

theorem smoothed_iid {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] (n : ℕ) (s v : ℝ) :
    smoothedLaw (sumLaw P n s) v=((iidLaw P n).prod (stdGaussian (V d))).map
      (fun z => s • ∑ i,z.1 i+√v • z.2) := by
  let f (z : Fin n→V d) := s • ∑ i,z i
  have H := Measure.map_prod_map (iidLaw P n) (stdGaussian (V d)) (f := f) (g := id)
    (by dsimp [f];fun_prop) measurable_id
  rw [Measure.map_id] at H
  rw [smoothedLaw,show sumLaw P n s=(iidLaw P n).map f from rfl,H,Measure.map_map (by fun_prop) (by dsimp [f];fun_prop)]
  rfl

theorem iidLaw_map {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] (n : ℕ)
    (f : V d→V d) (hf : Measurable f) :
    iidLaw (P.map f) n=(iidLaw P n).map (fun x i => f (x i)) := by
  let _ : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  exact (Measure.pi_map_pi (μ := fun _ : Fin n => P) (f := fun _ => f) (fun _ => hf.aemeasurable)).symm

theorem observedMean_identity {d n : ℕ} (Q : Measure (V d)) [IsProbabilityMeasure Q]
    (m : V d) (A : V d →L[ℝ] V d) (L : ℝ) (hn : 0<n) :
    observedMean (Q.map (fun x => m+A x)) A n L=
      (smoothedMean Q n L).map (fun z => m+(1/√(n:ℝ)) • A z) := by
  let f (x : V d) := m+A x
  let T (xs : Fin n→V d) (i : Fin n) := f (xs i)
  have hf : Measurable f := by dsimp [f];fun_prop
  have hT : Measurable T := by dsimp [T];fun_prop
  have H := Measure.map_prod_map (iidLaw Q n) (stdGaussian (V d)) (f := T) (g := id) hT measurable_id
  rw [Measure.map_id] at H
  change observedMean (Q.map f) A n L=_
  rw [observedMean,iidLaw_map Q n f hf,H,Measure.map_map (by fun_prop) (by fun_prop),
    smoothedMean,smoothed_iid,Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext w
  let s := 1/√(n:ℝ)
  let v : ℝ := smoothingVariance (eighth (L/n))
  change (1/(n:ℝ)) • (∑ i,(m+A (w.1 i)))+(√v/√(n:ℝ)) • A w.2=
    m+s • A (s • (∑ i,w.1 i)+√v • w.2)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hs : s*s=1/(n:ℝ) := by dsimp [s];rw [← sq,div_pow,sq_sqrt hn'.le];ring
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
    smul_add,smul_smul,one_div,mul_comm (n:ℝ)⁻¹, mul_inv_cancel₀ hn'.ne',one_smul,← map_sum,
    map_add,map_smul,map_smul,smul_add,smul_smul,smul_smul,hs]
  rw [show √v/√(n:ℝ)=s*√v by dsimp [s];ring,one_div]
  abel

/-- All-event error control carries over to the statistic computed from
the unstandardized sample, simultaneously for arbitrary physical means
and supplied covariance factors. -/
theorem observed_transfer {d n : ℕ} (Q : Measure (V d)) [IsProbabilityMeasure Q]
    (m : V d) (A : V d →L[ℝ] V d) (L : ℝ) (hn : 0<n) {c tail : ℝ≥0∞}
    (hh : ∀ F, MeasurableSet F → smoothedMean Q n L F≤c*stdGaussian (V d) F+tail)
    {E : Set (V d)} (hE : MeasurableSet E) :
    observedMean (Q.map (fun x => m+A x)) A n L E≤c*physicalReference m A n E+tail := by
  rw [observedMean_identity Q m A L hn,physicalReference,Measure.map_apply (by fun_prop) hE,Measure.map_apply (by fun_prop) hE]
  exact hh _ (hE.preimage (by fun_prop))

/-- The contact-scale comparison for the implementable physical statistic.
The mean, the covariance factor and the standardized law are all universally
quantified after the uniform index and error. -/
theorem observed_exponential_strong {d n : ℕ→ℕ} {η L : ℕ→ℝ} {D K : ℝ}
    (hD : 0≤D) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop, 0<n i)
    (hd : ∀ᶠ i in atTop, (d i:ℝ)≤D*L i) (hη₀ : ∀ᶠ i in atTop, 0≤η i)
    (hη : Tendsto (fun i => L i*η i) atTop (𝓝 0)) (hsize : Tendsto (fun i => L i^9/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ err : ℕ→ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ (Q : Measure (V (d i))) [IsProbabilityMeasure Q],
      IsotropicRow Q (η i) → ExponentialRow Q K → ∀ (m : V (d i)) (A : V (d i)→L[ℝ] V (d i)) E, MeasurableSet E →
      observedMean (Q.map (fun x => m+A x)) A (n i) (L i) E≤ENNReal.ofReal (exp (err i))*
        physicalReference m A (n i) E+ENNReal.ofReal (exp (-5*L i)) := by
  obtain ⟨err,herr,h⟩ := exponential_strong (K := K) hD hL hn hd hη₀ hη hsize
  refine ⟨err,herr,?_⟩
  filter_upwards [h,hn] with i hi hni
  intro Q hQ hc hex m A E hE
  exact observed_transfer Q m A (L i) hni (hi Q hc hex) hE

theorem observed_exponential_weak {d n : ℕ→ℕ} {η L : ℕ→ℝ} {D K : ℝ}
    (hD : 0≤D) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop, 0<n i)
    (hd : ∀ᶠ i in atTop, (d i:ℝ)≤D*L i) (hη₀ : ∀ᶠ i in atTop, 0≤η i)
    (hη : Tendsto η atTop (𝓝 0)) (hx : Tendsto (fun i => L i/n i) atTop (𝓝 0)) :
    ∃ err : ℕ→ℝ, Tendsto (fun i => err i/L i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ (Q : Measure (V (d i))) [IsProbabilityMeasure Q],
      IsotropicRow Q (η i) → ExponentialRow Q K → ∀ (m : V (d i)) (A : V (d i)→L[ℝ] V (d i)) E, MeasurableSet E →
      observedMean (Q.map (fun x => m+A x)) A (n i) (L i) E≤ENNReal.ofReal (exp (err i))*
        physicalReference m A (n i) E+ENNReal.ofReal (exp (-5*L i)) := by
  obtain ⟨err,herr,h⟩ := exponential_weak (K := K) hD hL hn hd hη₀ hη hx
  refine ⟨err,herr,?_⟩
  filter_upwards [h,hn] with i hi hni
  intro Q hQ hc hex m A E hE
  exact observed_transfer Q m A (L i) hni (hi Q hc hex) hE

end
end ConfidenceBalls.Raw
