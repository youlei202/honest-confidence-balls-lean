module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Tactic

/-!
# The density bound for a central chi-square summand

A gamma kernel with shape `k + 1` has its maximum at `k` in unit-rate
coordinates. On the interval `[k, k + sqrt k]` it is at least its maximum
divided by `exp 1`. Integrating there gives a finite-sample bound valid for
every real shape above one, including both parities of the chi-square degrees
of freedom. This argument uses Euler's integral in place of Stirling's formula.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace ConfidenceBalls.Contact

private theorem gammaKernel_upper {x k : ℝ} (hx : 0 ≤ x) (hk : 0 < k) :
    exp (-x) * x ^ k ≤ exp (k * log k - k) := by
  rcases hx.eq_or_lt with he | hp
  · rw [← he, zero_rpow hk.ne', mul_zero]
    exact (exp_pos _).le
  rw [rpow_def_of_pos hp, ← exp_add, exp_le_exp]
  have h := log_le_sub_one_of_pos (div_pos hp hk)
  rw [log_div hp.ne' hk.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hk.le
  field_simp [hk.ne'] at hh
  nlinarith

private theorem gammaKernel_lower {x k : ℝ} (hk : 0 < k) (hx : x ∈ Ioc k (k + √k)) :
    exp (k * log k - k - 1) ≤ exp (-x) * x ^ k := by
  have hp := hk.trans hx.1
  have hr : 0 < x / k := div_pos hp hk
  have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hr) hk.le
  rw [log_div hp.ne' hk.ne', inv_div] at hh
  have dist : (x-k)^2 ≤ k := by
    calc
      (x-k)^2 ≤ (√k)^2 := by gcongr; exacts [sub_nonneg.2 hx.1.le, by linarith [hx.2]]
      _ = k := sq_sqrt hk.le
  have diff : -1 ≤ k * (1-k/x) - (x-k) := by
    apply (mul_le_mul_iff_left₀ hp).mp
    field_simp
    nlinarith [hx.1.le]
  rw [rpow_def_of_pos hp, ← exp_add, exp_le_exp]
  linarith

private theorem gammaMass_near_mode {k : ℝ} (hk : 0 < k) :
    √k * exp (k * log k - k - 1) ≤ Gamma (k+1) := by
  have hk1 : 0 < k+1 := by linarith
  have hInt : IntegrableOn (fun x : ℝ ↦ exp (-x) * x ^ k) (Ioi 0) := by
    simpa using GammaIntegral_convergent hk1
  have hsub : Ioc k (k + √k) ⊆ Ioi 0 := fun _ hx ↦ hk.trans hx.1
  have hnn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ exp (-x) * x^k := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    exact ae_of_all _ fun x (hx : 0 < x) ↦ mul_nonneg (exp_pos _).le (rpow_nonneg hx.le _)
  calc
    _ = ∫ _ : ℝ in Ioc k (k+√k), exp (k * log k - k - 1) := by
      rw [setIntegral_const, volume_real_Ioc_of_le (by linarith [sqrt_nonneg k]), smul_eq_mul]
      ring
    _ ≤ ∫ x in Ioc k (k+√k), exp (-x) * x^k := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (exp_pos _).le) (hInt.mono_set hsub)
      exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun _ hx ↦ gammaKernel_lower hk hx)
    _ ≤ ∫ x in Ioi (0 : ℝ), exp (-x) * x^k :=
      setIntegral_mono_set hInt hnn (ae_of_all _ hsub)
    _ = Gamma (k+1) := by simp [Gamma_eq_integral hk1]

/-- Every shape `k+1 > 1` has density at most `rate * exp 1 / sqrt k`. -/
theorem gammaDensityBound {k rate : ℝ} (hk : 0 < k) (hr : 0 < rate) (x : ℝ) :
    gammaPDFReal (k+1) rate x ≤ rate * exp 1 / √k := by
  by_cases hx : 0 ≤ x
  · have hG := Gamma_pos_of_pos (show 0 < k+1 by linarith)
    have hmode : exp (k * log k - k) * √k ≤ exp 1 * Gamma (k+1) := by
      have hm := mul_le_mul_of_nonneg_left (gammaMass_near_mode hk) (exp_pos 1).le
      calc
        _ = exp 1 * (√k * exp (k * log k - k - 1)) := by
          rw [mul_left_comm, ← exp_add, show 1 + (k * log k - k - 1) = k * log k - k by ring]
          ring
        _ ≤ _ := hm
    have eqn : gammaPDFReal (k+1) rate x =
        rate / Gamma (k+1) * (exp (-(rate * x)) * (rate*x)^k) := by
      rw [gammaPDFReal, ite_eq_left hx, add_sub_cancel_right, rpow_add_one hr.ne', mul_rpow hr.le hx]
      ring
    rw [eqn]
    calc
      _ ≤ rate / Gamma (k+1) * exp (k * log k - k) :=
        mul_le_mul_of_nonneg_left (gammaKernel_upper (mul_nonneg hr.le hx) hk) (by positivity)
      _ = rate * (exp (k * log k - k) / Gamma (k+1)) := by ring
      _ ≤ rate * (exp 1 / √k) :=
        mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hG (sqrt_pos.2 hk)).2 hmode) hr.le
      _ = _ := by ring
  · simp only [gammaPDFReal, ite_eq_right hx]
    positivity

/-- In a tilted quadratic score a positive multiple of a chi-square variable is
a gamma law with a positive rate. A negative multiple is its reflection. -/
theorem gammaMeasureDomination {k rate : ℝ} (hk : 0 < k) (hr : 0 < rate) :
    gammaMeasure (k+1) rate ≤ ENNReal.ofReal (rate * exp 1 / √k) • volume := by
  rw [gammaMeasure, ← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (gammaDensityBound hk hr x))

/-- The domination constant is identical for a negative eigenvalue. -/
theorem reflectedDomination {ν : Measure ℝ} {M : ℝ≥0∞} (hν : ν ≤ M • volume) :
    ν.map Neg.neg ≤ M • volume := by
  have h := Measure.map_mono hν (measurable_neg : Measurable (Neg.neg : ℝ → ℝ))
  rwa [Measure.map_smul M measurable_neg.aemeasurable, (Measure.measurePreserving_neg volume).map_eq] at h

/-- If `shape = (d-1)/2` and `(d-3)/2 ≥ c L`, the density bound scales with `1/√L`. -/
theorem chiSquareDomination {d : ℕ} {rate c L : ℝ} (hr : 0 < rate) (hc : 0 < c) (hL : 0 < L)
    (hd : c * L ≤ ((d : ℝ)-3)/2) :
    gammaMeasure (((d : ℝ)-1)/2) rate ≤ ENNReal.ofReal ((rate * exp 1 / √c) / √L) • volume := by
  let k := ((d : ℝ)-3)/2
  have hk : 0 < k := (mul_pos hc hL).trans_le hd
  have hShape : ((d : ℝ)-1)/2 = k+1 := by dsimp [k]; ring
  rw [hShape]
  refine (gammaMeasureDomination hk hr).trans ?_
  have hsq := sqrt_le_sqrt hd
  rw [sqrt_mul hc.le] at hsq
  have ht : rate * exp 1 / √k ≤ (rate * exp 1 / √c) / √L := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (sqrt_pos.2 hc) (sqrt_pos.2 hL)) hsq
  intro s
  change ENNReal.ofReal _ * volume s ≤ ENNReal.ofReal _ * volume s
  exact mul_le_mul (ENNReal.ofReal_le_ofReal ht) le_rfl (by positivity) (by positivity)

end ConfidenceBalls.Contact
