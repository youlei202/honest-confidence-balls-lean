module

public import ConfidenceBalls.RawPolyRates

/-! Uniform all-event bounds under the exact polynomial sample-size powers.
The pilot center is universal on its good set and the statistic itself
clips original observations, without subtracting their unknown clipped mean. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

def fullClipError (d n : ℕ) (D q K η L T : ℝ) :=
  clipError d n D q K η L T+(2*centralMultiplier D+1)*√L*clipDisplacement q K T n

private theorem tuned_events {d n : ℕ→ℕ} {L η T : ℕ→ℝ} {D q K : ℝ}
    (hD : 0≤D) (hq : 2≤q) (hK : 0≤K) (hL : Tendsto L atTop atTop)
    (hn : ∀ᶠ i in atTop, 0<n i) (hd₀ : ∀ᶠ i in atTop, 0<d i)
    (hd : ∀ᶠ i in atTop, (d i:ℝ)≤D*L i) (hη₀ : ∀ᶠ i in atTop, 0≤η i)
    (hT : ∀ᶠ i in atTop, 1≤T i)
    (hr : Tendsto (fun i => clipRoot (d i) (n i) (L i) (T i)) atTop (𝓝 0))
    (hη : Tendsto (fun i => clipCovError q K (η i) (T i)) atTop (𝓝 0))
    (hb : Tendsto (fun i => clipDisplacement q K (T i) (n i)/√(L i)) atTop (𝓝 0)) :
    let err i := fullClipError (d i) (n i) D q K (η i) (L i) (T i)
    Tendsto (fun i => err i/L i) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∀ (P : Measure (V (d i))) [IsProbabilityMeasure P], IsotropicRow P (η i) →
      PolynomialRow P q K → ∀ (a : V (d i)), ‖a‖≤1 → ∀ E, MeasurableSet E →
        clippedStatistic P a (T i) (n i) (L i) E≤ENNReal.ofReal (exp (err i))*stdGaussian (V (d i)) E+
          2*ENNReal.ofReal (exp (-4*L i)) := by
  let e i := clipError (d i) (n i) D q K (η i) (L i) (T i)
  let C := errorCoefficient D (boundedConstant D)
  let a := 2*centralMultiplier D+1
  have hex : Tendsto (fun i => exp (-L i)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL)
  have he : Tendsto (fun i => e i/L i) atTop (𝓝 0) := by
    have H := ((hη.add hr).const_mul C).add (hex.div_atTop hL)
    simp only [add_zero,mul_zero] at H
    apply H.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with i hl
    dsimp [e,clipError,C]
    field_simp [hl.ne']
  have herr := he.add (hb.const_mul a)
  simp only [mul_zero,add_zero] at herr
  refine ⟨herr.congr' ?_,?_⟩
  · filter_upwards [hL.eventually_gt_atTop 0] with i hl
    dsimp [fullClipError,e,a]
    field_simp [(sqrt_pos.2 hl).ne',hl.ne']
    ring_nf
    rw [sq_sqrt hl.le]
  · have hm := (hη.add hr).const_mul (boundedConstant D)
    have hDr := hr.const_mul (24*D)
    simp only [add_zero,mul_zero] at hm hDr
    filter_upwards [hL.eventually_gt_atTop 0,hn,hd₀,hd,hη₀,hT,
      hr.eventually_le_const (by norm_num : (0:ℝ)<1/8),hDr.eventually_le_const zero_lt_one,
      hm.eventually_le_const (by norm_num : (0:ℝ)<1/2),hb.eventually_le_const zero_lt_one,
      he.eventually_le_const zero_lt_one] with i hl hni hd' hdi hηi hTi hri hDri hmi hbi hei
    intro P hprob hP hPoly z hz E hE
    have hb' : clipDisplacement q K (T i) (n i)≤√(L i) := by
      simpa only [one_mul] using (div_le_iff₀ (sqrt_pos.2 hl)).1 hbi
    have he' : e i≤L i := by simpa only [one_mul] using (div_le_iff₀ hl).1 hei
    have HH := polynomial_calibrated P hd' hq hK hP hηi hPoly hz hTi hD hl hni hdi hri hDri hmi hb' hE
    apply HH.trans
    have ht₁ := ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith only [he'] : e i-5*L i≤-4*L i))
    have ht₂ := ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith only [hl.le] : -5*L i≤-4*L i))
    rw [add_assoc,show 2*ENNReal.ofReal (exp (-4*L i))=ENNReal.ofReal (exp (-4*L i))+ENNReal.ofReal (exp (-4*L i)) from two_mul _]
    exact add_le_add_right (add_le_add ht₁ ht₂) _

/-- Under L d^(1+1/ν)/n → 0, the logarithmic error is o(L), with one
deterministic error sequence uniform over all qualifying row laws and
all good preliminary centers. -/
theorem polynomial_weak {d n : ℕ→ℕ} {L η : ℕ→ℝ} {D ν K : ℝ}
    (hD : 0≤D) (hν : 0<ν) (hK : 0≤K) (hL : Tendsto L atTop atTop)
    (hn : ∀ᶠ i in atTop, 0<n i) (hd₀ : ∀ᶠ i in atTop, 0<d i)
    (hd : ∀ᶠ i in atTop, (d i:ℝ)≤D*L i) (hη₀ : ∀ᶠ i in atTop, 0≤η i)
    (hη : Tendsto η atTop (𝓝 0)) (hg : Tendsto (fun i => L i*(d i:ℝ)^(1+1/ν)/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ T err : ℕ→ℝ, Tendsto (fun i => err i/L i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ (P : Measure (V (d i))) [IsProbabilityMeasure P], IsotropicRow P (η i) →
      PolynomialRow P (2+ν) K → ∀ (a : V (d i)), ‖a‖≤1 → ∀ E, MeasurableSet E →
        clippedStatistic P a (T i) (n i) (L i) E≤ENNReal.ofReal (exp (err i))*stdGaussian (V (d i)) E+
          2*ENNReal.ofReal (exp (-4*L i)) := by
  obtain ⟨hT,hr,hc,hb⟩ := weak_rates (K := K) hν hL hn hd₀ hη hg
  exact ⟨_,_,tuned_events hD (by linarith) hK hL hn hd₀ hd hη₀ hT hr hc hb⟩

private theorem removeL {f L : ℕ→ℝ} (hL : Tendsto L atTop atTop)
    (h : Tendsto (fun i => L i*f i) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  apply (h.div_atTop hL).congr'
  filter_upwards [hL.eventually_gt_atTop 0] with i hi
  field_simp [hi.ne']

/-- Contact precision for actually clipped rows with a good preliminary
center. The sample-size hypothesis is L^(10+11/ν)/n → 0. -/
theorem polynomial_strong {d n : ℕ→ℕ} {L η : ℕ→ℝ} {D ν K : ℝ}
    (hD : 0≤D) (hν : 0<ν) (hK : 0≤K) (hL : Tendsto L atTop atTop)
    (hn : ∀ᶠ i in atTop, 0<n i) (hd₀ : ∀ᶠ i in atTop, 0<d i)
    (hd : ∀ᶠ i in atTop, (d i:ℝ)≤D*L i) (hη₀ : ∀ᶠ i in atTop, 0≤η i)
    (hη : Tendsto (fun i => L i*η i) atTop (𝓝 0))
    (hg : Tendsto (fun i => (L i)^(10+11/ν)/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ T err : ℕ→ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ (P : Measure (V (d i))) [IsProbabilityMeasure P], IsotropicRow P (η i) →
      PolynomialRow P (2+ν) K → ∀ (a : V (d i)), ‖a‖≤1 → ∀ E, MeasurableSet E →
        clippedStatistic P a (T i) (n i) (L i) E≤ENNReal.ofReal (exp (err i))*stdGaussian (V (d i)) E+
          2*ENNReal.ofReal (exp (-4*L i)) := by
  let T i := strongTuning ν (n i) (L i)
  let q := 2+ν
  let C := errorCoefficient D (boundedConstant D)
  let a := 2*centralMultiplier D+1
  obtain ⟨hT,hr,hc,hb⟩ := strong_rates (K := K) hν hD hL hn hd₀ hd hη hg
  have hb' : Tendsto (fun i => clipDisplacement q K (T i) (n i)/√(L i)) atTop (𝓝 0) := by
    apply (hb.div_atTop hL).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with i hi
    have h := sq_sqrt hi.le
    change √(L i)*clipDisplacement q K (T i) (n i)/L i=_
    field_simp [(sqrt_pos.2 hi).ne',hi.ne']
    nlinarith only [congrArg (fun x : ℝ => clipDisplacement q K (T i) (n i)*x) h]
  have h := tuned_events hD (by linarith : 2≤q) hK hL hn hd₀ hd hη₀ hT (removeL hL hr) (removeL hL hc) hb'
  refine ⟨T,_,?_,h.2⟩
  have hex : Tendsto (fun i => exp (-L i)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hL)
  have herr := (((hc.add hr).const_mul C).add hex).add (hb.const_mul a)
  simp only [add_zero,mul_zero] at herr
  apply herr.congr
  intro i
  dsimp [fullClipError,clipError,C,a,q,T]
  ring

end
end ConfidenceBalls.Raw
