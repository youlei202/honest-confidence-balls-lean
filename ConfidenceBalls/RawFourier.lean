module

public import ConfidenceBalls.RawDensity
public import ConfidenceBalls.RawTilt

/-! A finite-sample pointwise bound on the actual density of a smoothed
sum. Its inputs are a row Laplace transform and low-frequency estimates
for a single tilted row. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

theorem bump_eq_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ} (hv : 0<v) (z x : E) :
    bump v z x=exp (-‖(1/√v) • (z-x)‖^2/2) := by
  rw [bump,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow,div_pow,sq_sqrt hv.le]
  congr 1
  ring

/-- At `z`, the density relative to the standard Gaussian is bounded by
a row moment generating factor and two Gaussian frequency contributions.
The sum, smoothing, exponential tilt and density are all explicit. -/
theorem density_at {d n : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    (s : ℝ) (z : V d) {v a H : ℝ} (hv : 0<v) (ha : 0≤a)
    (hint : Integrable (fun x => exp ⟪x,s • z⟫) P)
    (hchar : ∀ t : V d, ‖t‖^2≤H →
      ‖charFun (tilt P (s • z)) (s • ((1/√v) • t))‖^n≤exp (-(a/2)*‖t‖^2)) :
    prefactor v z*(∫ x, bump v z x ∂sumLaw P n s) ≤
      exp (-(d:ℝ)*log v/2 - ‖z‖^2/2 + v*‖z‖^2/2) * (normalizer P (s • z))^n *
      (exp (-(d:ℝ)*log (1+a)/2)+exp ((d:ℝ)*log 2/2-H/4)) := by
  let Q := sumLaw P n s
  have hM : 0<normalizer P (s • z) := integral_exp_pos hint
  have hQ : Integrable (fun x => exp ⟪x,z⟫) Q :=
    Integrable.of_integral_ne_zero ((normalizer_sum P n s z).trans_ne (pow_pos hM _).ne')
  let _ : IsProbabilityMeasure (tilt Q z) := isProbabilityMeasure_tilted hQ
  have ht := integral_bump_tilt Q hv z z hQ
  have hh := smoothing_cutoff (tilt Q z) (z-v • z) (1/√v) ha (H := H) (fun t h =>
    (show ‖charFun (tilt Q z) ((1/√v) • t)‖=‖charFun (tilt P (s • z)) (s • ((1/√v) • t))‖^n by
      rw [show Q=sumLaw P n s from rfl,tilt_sum_char,norm_pow]).le.trans (hchar t h))
  have hid : (∫ x, bump v (z-v • z) x ∂tilt Q z)=
      (∫ x, exp (-‖(1/√v) • (z-v • z-x)‖^2/2) ∂tilt Q z) :=
    integral_congr_ae (ae_of_all _ fun x => bump_eq_scaled hv _ _)
  change (∫ x, bump v z x ∂Q)=_*(normalizer Q z)*(∫ x, bump v (z-v • z) x ∂tilt Q z) at ht
  change prefactor v z*(∫ x, bump v z x ∂Q)≤_
  rw [ht,normalizer_sum,real_inner_self_eq_norm_sq,← mul_assoc,← mul_assoc,prefactor,← exp_add]
  rw [show -(d:ℝ)*log v/2+‖z‖^2/2+(-‖z‖^2+v*‖z‖^2/2)=
    -(d:ℝ)*log v/2-‖z‖^2/2+v*‖z‖^2/2 by ring,hid]
  exact mul_le_mul_of_nonneg_left (by simpa only [Fintype.card_fin] using hh)
    (mul_nonneg (exp_pos _).le (pow_pos hM _).le)

/-- The low-frequency input follows from ordinary directional centered
moments. The tilted mean can be large because centering only changes
the phase of the characteristic function. -/
theorem low_frequency {d n : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] (m t : V d)
    {η a r : ℝ}
    (hmem : MemLp (fun x => ⟪x,t⟫) 3 (P.map (fun x => x-m)))
    (hmean : ∫ x, ⟪x,t⟫ ∂P.map (fun x => x-m)=0)
    (hvar : moment2 (P.map (fun x => x-m)) t≤2)
    (hlo : (1-η)*‖t‖^2≤moment2 (P.map (fun x => x-m)) t)
    (hm3 : moment3 (P.map (fun x => x-m)) t≤a*‖t‖^3) (ht : a*‖t‖≤r) :
    ‖charFun P t‖^n≤exp (-(1-η-8*r)*(n:ℝ)*‖t‖^2/2) := by
  let f (x : V d) := x-m
  let _ : IsProbabilityMeasure (P.map f) :=
    ⟨by rw [Measure.map_apply (by dsimp [f];fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  rw [← center_char_modulus P m t]
  exact row_power (P.map f) t n hmem hmean hvar hlo hm3 ht

end
end ConfidenceBalls.Raw
