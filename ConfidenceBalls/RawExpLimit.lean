module

public import ConfidenceBalls.RawCalibration

/-! Uniform comparison for increasing dimension and changing row laws in
the exponential-moment class. Under L⁹/n → 0 the multiplicative error tends
to one, which preserves the Gaussian contact prefactor. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

def expError (D K L η : ℝ) (n : ℕ) :=
  errorCoefficient D (expConstant K D)*L*(η+eighth (L/n))+exp (-L)

def smoothedMean {d : ℕ} (P : Measure (V d)) (n : ℕ) (L : ℝ) :=
  smoothedLaw (sumLaw P n (1/√(n:ℝ))) (smoothingVariance (eighth (L/n)))

/-- All-event comparison whose error budget is common to every row law
satisfying the same moment and covariance bounds at a given index. -/
theorem exponential_events {d n : ℕ→ℕ} {η L : ℕ→ℝ} {D K : ℝ}
    (hD : 0≤D) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop, 0<n i)
    (hd : ∀ᶠ i in atTop, (d i:ℝ)≤D*L i) (hη₀ : ∀ᶠ i in atTop, 0≤η i)
    (hη : Tendsto η atTop (𝓝 0)) (hx : Tendsto (fun i => L i/n i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ (P : Measure (V (d i))) [IsProbabilityMeasure P],
      IsotropicRow P (η i) → ExponentialRow P K → ∀ E, MeasurableSet E →
      smoothedMean P (n i) (L i) E≤ENNReal.ofReal (exp (expError D K (L i) (η i) (n i)))*
        stdGaussian (V (d i)) E+ENNReal.ofReal (exp (-5*L i)) := by
  let r i := eighth (L i/n i)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_eighth hx
  have hr' : Tendsto (fun i => 24*D*r i) atTop (𝓝 0) := by simpa using hr.const_mul (24*D)
  have ha : Tendsto (fun i => K*(centralMultiplier D*(r i)^4)) atTop (𝓝 0) := by
    simpa using ((hr.pow 4).const_mul (centralMultiplier D)).const_mul K
  have hm : Tendsto (fun i => expConstant K D*(η i+r i)) atTop (𝓝 0) := by
    simpa using (hη.add hr).const_mul (expConstant K D)
  filter_upwards [hL.eventually_gt_atTop 0,hn,hd,hη₀,
    hr.eventually_le_const (by norm_num : (0:ℝ)<1/8),
    hr'.eventually_le_const zero_lt_one,ha.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    hm.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with i hi hni hdi hηi hri hDi hai hmi
  intro P hprob hP hK E hE
  exact exponential_calibrated P hP hηi hK hD hi hni hdi hri hDi hai hmi hE

theorem expError_weak {n : ℕ→ℕ} {η L : ℕ→ℝ} (D K : ℝ) (hL : Tendsto L atTop atTop)
    (hη : Tendsto η atTop (𝓝 0)) (hx : Tendsto (fun i => L i/n i) atTop (𝓝 0)) :
    Tendsto (fun i => expError D K (L i) (η i) (n i)/L i) atTop (𝓝 0) := by
  let C := errorCoefficient D (expConstant K D)
  have hr := tendsto_eighth hx
  have h₁ : Tendsto (fun i => C*(η i+eighth (L i/n i))) atTop (𝓝 0) := by simpa using (hη.add hr).const_mul C
  have hex : Tendsto (fun i => exp (-L i)) atTop (𝓝 0) := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL)
  have h₂ : Tendsto (fun i => exp (-L i)/L i) atTop (𝓝 0) := hex.div_atTop hL
  apply (show Tendsto (fun i => C*(η i+eighth (L i/n i))+exp (-L i)/L i) atTop (𝓝 0) by simpa using h₁.add h₂).congr'
  filter_upwards [hL.eventually_gt_atTop 0] with i hi
  dsimp [expError,C]
  field_simp [hi.ne']

theorem expError_strong {n : ℕ→ℕ} {η L : ℕ→ℝ} (D K : ℝ) (hL : Tendsto L atTop atTop)
    (hη : Tendsto (fun i => L i*η i) atTop (𝓝 0))
    (hsize : Tendsto (fun i => L i^9/(n i:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => expError D K (L i) (η i) (n i)) atTop (𝓝 0) := by
  let C := errorCoefficient D (expConstant K D)
  have hpow := tendsto_eighth hsize
  have hLr : Tendsto (fun i => L i*eighth (L i/n i)) atTop (𝓝 0) := by
    apply hpow.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with i h
    rw [eighth_scale h.le (div_nonneg h.le (Nat.cast_nonneg _))]
    congr 1
    ring
  have hex : Tendsto (fun i => exp (-L i)) atTop (𝓝 0) := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL)
  have hg : Tendsto (fun i => C*(L i*η i+L i*eighth (L i/n i))+exp (-L i)) atTop (𝓝 0) := by
    simpa using ((hη.add hLr).const_mul C).add hex
  apply hg.congr
  intro i
  dsimp [expError,C]
  ring

/-- Weak log-density error o(L) and an exp(-5L) exceptional term, uniform
over the full directional exponential-moment class. -/
theorem exponential_weak {d n : ℕ→ℕ} {η L : ℕ→ℝ} {D K : ℝ}
    (hD : 0≤D) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop, 0<n i)
    (hd : ∀ᶠ i in atTop, (d i:ℝ)≤D*L i) (hη₀ : ∀ᶠ i in atTop, 0≤η i)
    (hη : Tendsto η atTop (𝓝 0)) (hx : Tendsto (fun i => L i/n i) atTop (𝓝 0)) :
    ∃ err : ℕ→ℝ, Tendsto (fun i => err i/L i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ (P : Measure (V (d i))) [IsProbabilityMeasure P],
      IsotropicRow P (η i) → ExponentialRow P K → ∀ E, MeasurableSet E →
      smoothedMean P (n i) (L i) E≤ENNReal.ofReal (exp (err i))*
        stdGaussian (V (d i)) E+ENNReal.ofReal (exp (-5*L i)) :=
  ⟨_,expError_weak D K hL hη hx,exponential_events hD hL hn hd hη₀ hη hx⟩

/-- Contact precision under exactly L⁹/n → 0 and covariance error o(1/L).
The statistic is the same one as at weak precision. -/
theorem exponential_strong {d n : ℕ→ℕ} {η L : ℕ→ℝ} {D K : ℝ}
    (hD : 0≤D) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop, 0<n i)
    (hd : ∀ᶠ i in atTop, (d i:ℝ)≤D*L i) (hη₀ : ∀ᶠ i in atTop, 0≤η i)
    (hη : Tendsto (fun i => L i*η i) atTop (𝓝 0))
    (hsize : Tendsto (fun i => L i^9/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ err : ℕ→ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ (P : Measure (V (d i))) [IsProbabilityMeasure P],
      IsotropicRow P (η i) → ExponentialRow P K → ∀ E, MeasurableSet E →
      smoothedMean P (n i) (L i) E≤ENNReal.ofReal (exp (err i))*
        stdGaussian (V (d i)) E+ENNReal.ofReal (exp (-5*L i)) := by
  have hη' : Tendsto η atTop (𝓝 0) := by
    apply (hη.div_atTop hL).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with i h
    field_simp [h.ne']
  have hi : Tendsto (fun i => (L i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL
  have hx : Tendsto (fun i => L i/(n i:ℝ)) atTop (𝓝 0) := by
    apply (show Tendsto (fun i => (L i^9/(n i:ℝ))*((L i)⁻¹)^8) atTop (𝓝 0) by simpa using hsize.mul (hi.pow 8)).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with i h
    field_simp [h.ne']
  exact ⟨_,expError_strong D K hL hη hsize,exponential_events hD hL hn hd hη₀ hη' hx⟩

end
end ConfidenceBalls.Raw
