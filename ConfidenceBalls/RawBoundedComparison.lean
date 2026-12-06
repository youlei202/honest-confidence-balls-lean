module

public import ConfidenceBalls.RawLaplace
public import ConfidenceBalls.Transfer

/-! An all-event comparison, with explicit distortion and exceptional
probability, for smoothed iid centered observations having a directional
covariance bound and an almost-sure Euclidean norm bound. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

def boundedFactor (d : ℕ) (η R v u H k A : ℝ) :=
  let c := exp (-2*k)-16*R*u*exp (2*k)
  exp (((1/2+k)*(1+η)-1/2+v/2)*A^2) *
    (exp (-(d:ℝ)*log (v+c*(1-η))/2)+exp ((d:ℝ)*log (2/v)/2-H/4))

/-- The probability of every event under the explicitly randomized
statistic is bounded by the Gaussian event probability times the indicated
factor, plus the outer tail. No density or comparison assumption appears
in the hypotheses. -/
theorem bounded_comparison {d n : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {η R : ℝ} (hP : IsotropicRow P η) (hR : ∀ᵐ x ∂P, ‖x‖≤R) (hη : 0≤η) (hη' : η≤1)
    {s : ℝ} {v : ℝ≥0} {u H k A B : ℝ} (hs : 0<s) (hn : (n:ℝ)*s^2=1)
    (hv : 0<v) (hu : 0≤u) (hcut : s^2*H≤(v:ℝ)*u^2) (hk : R*s*A≤k)
    (hA : 0<A) (hB : 0<B) (hBA : B≤A) (hk' : k≤1)
    (hsmall : exp (2*k)*(1+η)*u^2≤2) (hpos : 0≤exp (-2*k)-16*R*u*exp (2*k))
    {E : Set (V d)} (hE : MeasurableSet E) :
    smoothedLaw (sumLaw P n s) v E ≤
      ENNReal.ofReal (boundedFactor d η R v u H k A)*stdGaussian (V d) E+
      ENNReal.ofReal (exp (((1/2+k)*(1+η)+(v:ℝ)/2)*B^2+(d:ℝ)*log 4-B*A/2)) := by
  let Q := sumLaw P n s
  let G := stdGaussian (V d)
  let central : Set (V d) := {z | ‖z‖<A}
  let c := exp (-2*k)-16*R*u*exp (2*k)
  let a := c*(1-η)/(v:ℝ)
  let e := (1/2+k)*(1+η)-1/2+(v:ℝ)/2
  have hv' : (0:ℝ)<v := hv
  have hR₀ : 0≤R := by obtain ⟨x,hx⟩ := hR.exists;exact (norm_nonneg _).trans hx
  have hk₀ := (mul_nonneg (mul_nonneg hR₀ hs.le) hA.le).trans hk
  have he : 0≤e := by dsimp [e];nlinarith only [hη,hk₀,hv'.le,mul_nonneg hk₀ hη]
  have ha : 0≤a := div_nonneg (mul_nonneg hpos (sub_nonneg.mpr hη')) hv'.le
  have hlog : log v+log (1+a) = log ((v:ℝ)+c*(1-η)) := by
    rw [← log_mul hv'.ne' (by positivity : 1+a≠0)]
    congr 1
    dsimp [a]
    field_simp
  have hlow z (hz : z∈central) :
      prefactor v z*(∫ x, bump v z x ∂Q)≤boundedFactor d η R v u H k A := by
    have hz' : ‖z‖≤A := le_of_lt hz
    have hkz : R*‖s • z‖≤k := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,← mul_assoc]
      exact (mul_le_mul_of_nonneg_left hz' (mul_nonneg hR₀ hs.le)).trans hk
    have h := bounded_density_at P hP hR hη hη' z hs hn hv' hu hcut hkz hk' hsmall hpos
    change _≤exp (-(d:ℝ)*log v/2+e*‖z‖^2)*(exp (-(d:ℝ)*log (1+a)/2)+exp ((d:ℝ)*log 2/2-H/4)) at h
    apply h.trans
    have hbound := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' 2) he
    rw [exp_add,mul_assoc,show exp (-(d:ℝ)*log v/2) * (exp (e*‖z‖^2) *
      (exp (-(d:ℝ)*log (1+a)/2)+exp ((d:ℝ)*log 2/2-H/4)))=
      exp (e*‖z‖^2) * (exp (-(d:ℝ)*log v/2)*exp (-(d:ℝ)*log (1+a)/2)+
        exp (-(d:ℝ)*log v/2)*exp ((d:ℝ)*log 2/2-H/4)) by ring,← exp_add,← exp_add]
    change _≤exp (e*A^2)*_
    apply mul_le_mul (exp_le_exp.mpr hbound) _ (add_nonneg (exp_nonneg _) (exp_nonneg _)) (exp_nonneg _)
    apply add_le_add <;> apply exp_le_exp.mpr
    · rw [← hlog]
      ring_nf
      exact le_rfl
    · rw [log_div (by norm_num) hv'.ne']
      ring_nf
      exact le_rfl
  have ht := bounded_outer P hP hη hR hs hn hv'.le hB hA
    ((mul_le_mul_of_nonneg_left hBA (mul_nonneg hR₀ hs.le)).trans hk) hk'
  have hc : MeasurableSet central := measurableSet_lt (by fun_prop) measurable_const
  have hc' : centralᶜ={z : V d | A≤‖z‖} := by ext; simp [central]
  have htail : smoothedLaw Q v centralᶜ≤ENNReal.ofReal
      (exp (((1/2+k)*(1+η)+(v:ℝ)/2)*B^2+(d:ℝ)*log 4-B*A/2)) := by rw [hc'];exact ht
  let f z := ENNReal.ofReal (prefactor v z*(∫ x, bump v z x ∂Q))
  have hd : G.withDensity f=smoothedLaw Q v := smoothed_density Q hv
  change smoothedLaw Q v E≤_
  rw [← hd] at htail ⊢
  have H := Transfer.central_density_transfer G (f := f) (g := fun _ => 1) measurable_const hc hE
    (ENNReal.ofReal (boundedFactor d η R v u H k A)) _ (ae_of_all _ (fun z hz => by
      rw [mul_one];exact ENNReal.ofReal_le_ofReal (hlow z hz))) htail
  have hunit : G.withDensity (fun _ => 1)=G := withDensity_one
  rw [hunit] at H
  exact H

end
end ConfidenceBalls.Raw
