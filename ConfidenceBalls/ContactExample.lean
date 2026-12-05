module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-!
# A quantitative contact-gap calculation for the worked three-study design

In the supplement's projected-mean lower bound, `q` is the upper unit-cost
radial root at dimension ratio one. The two clean-pair GLS variances are
`49/410` and `1/6`. The assertions below check the arithmetic in the weaker
analytic contact-gap bounds. They do not use a rounded value of the root.
-/

@[expose] public section

open Real

namespace ConfidenceBalls.Contact.Example

/-- An explicit finite exponential-series certificate for the upper radial root. -/
theorem radialRootUpper {q : ℝ} (hq : 0 < q) (hroot : q - 1 - log q = 2) :
    q < 451/100 := by
  have hexp : (451/100 : ℝ) < exp (151/100) := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (show (0:ℝ) ≤ 151/100 by norm_num) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hlog : log (451/100) < 151/100 := (log_lt_iff_lt_exp (by norm_num)).2 hexp
  by_contra! h
  have hupper := log_le_sub_one_of_pos (div_pos hq (show (0:ℝ) < 451/100 by norm_num))
  rw [log_div hq.ne' (by norm_num : (451/100 : ℝ) ≠ 0)] at hupper
  linarith

/-- The lower bound obtained from the two projected bias vectors at contact. -/
noncomputable def projectedMixtureLower (q otherVar precision ownWeight : ℝ) : ℝ :=
  191/2235 + max (2110/2235 * √(8*otherVar - q/precision) -
    2 * ownWeight * √(q * (11/40))) 0 ^ 2 / 4

/-- The projected mixed lower bounds exceed 0.58 and 0.83. The corresponding
revealed upper bounds are below 0.539 and 0.752. -/
theorem workedDesignGap {q : ℝ} (hq : 0 < q) (hroot : q - 1 - log q = 2) :
    q * (49/410) < 539/1000 ∧ q/6 < 752/1000 ∧
    58/100 < projectedMixtureLower q (6/5) (1640/447) (1320/2235) ∧
    83/100 < projectedMixtureLower q (41/40) (640/149) (790/2235) := by
  have hq' := radialRootUpper hq hroot
  have hs : √(q * (11/40)) ≤ 1114/1000 := by
    apply (sqrt_le_iff).2
    constructor <;> linarith
  have h1 : (2893/1000 : ℝ) ≤ √(8*(6/5) - q/(1640/447)) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have h2 : (2673/1000 : ℝ) ≤ √(8*(41/40) - q/(640/149)) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · unfold projectedMixtureLower
    have h : (141/100 : ℝ) ≤
        max (2110/2235 * √(8*(6/5) - q/(1640/447)) - 2*(1320/2235)*√(q*(11/40))) 0 :=
      le_trans (by linarith) (le_max_left _ _)
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 141/100) h 2
    linarith
  · unfold projectedMixtureLower
    have h : (173/100 : ℝ) ≤
        max (2110/2235 * √(8*(41/40) - q/(640/149)) - 2*(790/2235)*√(q*(11/40))) 0 :=
      le_trans (by linarith) (le_max_left _ _)
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 173/100) h 2
    linarith

end ConfidenceBalls.Contact.Example
