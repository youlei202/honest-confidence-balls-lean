module

public import ConfidenceBalls.GaussianNorm
public import ConfidenceBalls.LowRankTails
public import ConfidenceBalls.OneSource
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Exponential moments of the three Gaussian pivots used for joint calibration.
The bounds are probabilities in the actual Gaussian laws. -/

@[expose] public section

namespace ConfidenceBalls.SingleUpper

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

noncomputable section

def central (a y : ℝ) : ℝ := (y-a-a*log (y/a))/2

def jointCost (a' a : ℝ) (S : OneSource.Gram) : ℝ :=
  (S.x-a')/2-a'/2*log (OneSource.residual S/a')+OneSource.oneSide a S.y

def finiteValue (a' a u t : ℝ) : ℝ :=
  sSup {v | ∃ S : OneSource.Gram, OneSource.PD S ∧ jointCost a' a S ≤ u ∧
    OneSource.diagnostic S = t ∧ OneSource.value S = v}

@[fun_prop] theorem measurable_central (a : ℝ) : Measurable (central a) := by
  unfold central
  fun_prop

@[fun_prop] theorem measurable_oneSide (a : ℝ) : Measurable (OneSource.oneSide a) := by
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (measurable_central a)
    measurable_const

/-- Layer cake integrated against the derivative of the exponential. -/
theorem exponential_of_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (htail : ∀ s > 0, μ.real {x | s ≤ f x} ≤ 2*exp (-s))
    {h : ℝ} (hh : 0 < h) (hh' : h < 1) :
    ∫⁻ x, ENNReal.ofReal (exp (h*f x)) ∂μ ≤ ENNReal.ofReal (2/(1-h)) := by
  let F (x : Ω) := max (f x) 0
  let g (t : ℝ) := h * exp (h*t)
  have hF : Measurable F := hf.max measurable_const
  have hF0 (x : Ω) : 0 ≤ F x := le_max_right _ _
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hg0 (t : ℝ) : 0 ≤ g t := mul_nonneg hh.le (exp_nonneg _)
  have hprimitive (u : ℝ) : ∫ t in (0:ℝ)..u, g t = exp (h*u)-1 := by
    have HD (t : ℝ) : HasDerivAt (fun v => exp (h*v)) (g t) t := by
      simpa [g,mul_comm] using (((hasDerivAt_id t).const_mul h).exp)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => HD t) (hg.intervalIntegrable 0 u)
  have hcalc := lintegral_comp_eq_lintegral_meas_le_mul μ
    (f := F) (ae_of_all _ hF0) hF.aemeasurable (g := g)
    (fun t _ => hg.intervalIntegrable _ _) (ae_of_all _ hg0)
  simp_rw [hprimitive] at hcalc
  have hprod {s : ℝ} (hs : 0 < s) :
      μ {x | s ≤ F x} * ENNReal.ofReal (g s) ≤ ENNReal.ofReal (2*h*exp ((h-1)*s)) := by
    have he : {x | s ≤ F x} = {x | s ≤ f x} := by
      ext x
      simp [F,le_max_iff,not_le.mpr hs]
    rw [he, ← ofReal_measureReal (measure_ne_top _ _)]
    calc
      _ ≤ ENNReal.ofReal (2*exp (-s)) * ENNReal.ofReal (g s) :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (htail s hs)) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [g]
        rw [show (h-1)*s = -s + h*s by ring, exp_add]
        ring
  have hpos : 0 < 1-h := sub_pos.mpr hh'
  have hex (x : Ω) : ENNReal.ofReal (exp (h*F x)) =
      1+ENNReal.ofReal (exp (h*F x)-1) := by
    have hp : 1 ≤ exp (h*F x) := one_le_exp (mul_nonneg hh.le (hF0 x))
    calc
      _ = ENNReal.ofReal (1+(exp (h*F x)-1)) := by congr 1; ring
      _ = _ := by rw [ENNReal.ofReal_add (by norm_num) (sub_nonneg.mpr hp),ENNReal.ofReal_one]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (exp (h*F x)) ∂μ := lintegral_mono fun x =>
      ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hh.le))
    _ = 1+∫⁻ t in Ioi 0, μ {x | t ≤ F x} * ENNReal.ofReal (g t) := by
      simp_rw [hex]
      rw [lintegral_add_left (f := fun _ => 1) measurable_const, hcalc]
      simp
    _ ≤ 1+∫⁻ t in Ioi 0, ENNReal.ofReal (2*h*exp ((h-1)*t)) := by
      apply add_le_add_right
      exact setLIntegral_mono' measurableSet_Ioi (fun _ hs => hprod hs)
    _ = ENNReal.ofReal (1+2*h/(1-h)) := by
      have hI := integrableOn_exp_mul_Ioi (a := h-1) (by linarith) 0
      rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul (2*h)) (ae_of_all _ (by intro x; positivity)),
        integral_const_mul,integral_exp_mul_Ioi (by linarith),mul_zero,exp_zero]
      have hr : 2*h*(-1/(h-1))=2*h/(1-h) := by
        have hs : h-1 = -(1-h) := by ring
        rw [hs,neg_div_neg_eq]; ring
      rw [hr,ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_one]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hpos]; field_simp; linarith)

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem central_tail {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    let a := (Fintype.card ι : ℝ)/L
    (GaussianNorm.law (0 : ι → ℝ)).real {x | s ≤ L*central a (GaussianNorm.normSq x/L)}
      ≤ 2*exp (-s) := by
  let a := (Fintype.card ι : ℝ)/L
  have ha : 0 < a := div_pos (by exact_mod_cast Fintype.card_pos) hL
  have ht := GaussianNorm.cost_tail (0 : ι → ℝ) hL (div_pos hs hL)
  dsimp only at ht ⊢
  simp only [GaussianNorm.normSq, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
    zero_div] at ht
  have he : -L*(s/L) = -s := by field_simp
  rw [he] at ht
  refine (measureReal_mono ?_).trans ht
  intro x hx
  let y := GaussianNorm.normSq x/L
  have hy : 0 ≤ y := div_nonneg (GaussianNorm.normSq_nonneg _) hL.le
  change s ≤ L*central a y at hx
  by_cases hy' : y=0
  · rw [hy'] at hx
    simp [central] at hx
    nlinarith [mul_neg_of_pos_of_neg hL (neg_lt_zero.mpr ha)]
  · change s/L ≤ Radial.rate a 0 y
    rw [Radial.central_rate ha (lt_of_le_of_ne hy (Ne.symm hy'))]
    exact (div_le_iff₀ hL).mpr (by simpa [central,mul_comm] using hx)

theorem oneSide_tail (m : ι → ℝ) {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    let a := (Fintype.card ι : ℝ)/L
    (GaussianNorm.law m).real {x | s ≤ L*OneSource.oneSide a (GaussianNorm.normSq x/L)}
      ≤ 2*exp (-s) := by
  let a := (Fintype.card ι : ℝ)/L
  have ha : 0 < a := div_pos (by exact_mod_cast Fintype.card_pos) hL
  have ht := GaussianNorm.cost_tail m hL (div_pos hs hL)
  dsimp only at ht ⊢
  rw [show -L*(s/L) = -s by field_simp] at ht
  refine (measureReal_mono ?_).trans ht
  intro x hx
  let y := GaussianNorm.normSq x/L
  have hy : 0 ≤ y := div_nonneg (GaussianNorm.normSq_nonneg _) hL.le
  change s ≤ L*OneSource.oneSide a y at hx
  by_cases hy' : y=0
  · rw [hy'] at hx
    simp [OneSource.oneSide,ha] at hx
    nlinarith [mul_neg_of_pos_of_neg hL (neg_lt_zero.mpr ha)]
  · change s/L ≤ Radial.rate a (GaussianNorm.normSq m/L) y
    apply ((div_le_iff₀ hL).mpr (by simpa [mul_comm] using hx)).trans
    exact (Radial.profiled_isLeast ha (lt_of_le_of_ne hy (Ne.symm hy'))).2
      ⟨_,div_nonneg (GaussianNorm.normSq_nonneg m) hL.le,rfl⟩

theorem normal_square_tail {s : ℝ} (hs : 0 < s) :
    (gaussianReal 0 1).real {x | s ≤ x^2/2} ≤ 2*exp (-s) := by
  let t := √(2*s)
  have ht : 0 ≤ t := sqrt_nonneg _
  have he : t^2=2*s := sq_sqrt (by positivity)
  have hb := LowRankTails.standard_cdf_upper ht
  have hset : {x : ℝ | s ≤ x^2/2} ⊆ Iic (-t) ∪ Ici t := by
    intro x hx
    change x ≤ -t ∨ t ≤ x
    by_contra! h
    change s ≤ x^2/2 at hx
    have := mul_pos (sub_pos.mpr h.2) (by linarith only [h.1] : 0 < t+x)
    nlinarith
  calc
    _ ≤ _ := measureReal_mono hset
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 2*exp (-(t^2/2)) := by rw [← LowRankTails.cdf_neg]; linarith
    _ = _ := by rw [he]; ring_nf

end
end ConfidenceBalls.SingleUpper
