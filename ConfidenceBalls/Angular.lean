module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-! Exact angular optimization for a potential reliable label. The nominal
cost fixes the bias length B. Profiling it pays only for the clean directions. -/

@[expose] public section

namespace ConfidenceBalls.Angular

open Real Set

noncomputable section

def reward (v x t : ℝ) : ℝ := x*t + v/2*log (1-t^2)
def envelope (v x : ℝ) : ℝ := sSup (reward v x '' Ioo (-1) 1)
def root (v x : ℝ) : ℝ := (v + √(v^2+4*x^2))/2
def nominal (W v h z B : ℝ) : ℝ := W+B*h/2-envelope v (√(B*z))
def positiveCost (v y : ℝ) : ℝ := if v < y then (y-v-v*log (y/v))/2 else 0

private theorem angular_pos {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) : 0 < 1-t^2 := by
  nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < 1+t by linarith [ht.1])]

theorem greatest_at_stationary {v x t : ℝ} (hv : 0 < v) (ht : t ∈ Ioo (-1:ℝ) 1)
    (he : x*(1-t^2)=v*t) : IsGreatest (reward v x '' Ioo (-1) 1) (reward v x t) := by
  refine ⟨⟨t,ht,rfl⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have ht' := angular_pos ht
  have hu' := angular_pos hu
  have hl := log_le_sub_one_of_pos (div_pos hu' ht')
  rw [log_div hu'.ne' ht'.ne'] at hl
  have hl' : (log (1-u^2)-log (1-t^2))*(1-t^2) ≤ t^2-u^2 := by
    have := (le_div_iff₀ ht').mp (show log (1-u^2)-log (1-t^2)+1 ≤ (1-u^2)/(1-t^2) by linarith)
    linarith
  apply (mul_le_mul_iff_left₀ ht').mp
  unfold reward
  have hx : x*u*(1-t^2)-x*t*(1-t^2) = v*t*(u-t) := by linear_combination (u-t)*he
  nlinarith only [mul_le_mul_of_nonneg_left hl' (show 0 ≤ v/2 by positivity),
    mul_nonneg hv.le (sq_nonneg (u-t)), hx]

theorem optimizer {v : ℝ} (hv : 0 < v) (x : ℝ) :
    let r := root v x
    x/r ∈ Ioo (-1:ℝ) 1 ∧ envelope v x = r-v - v/2*log (r/v) := by
  let r := root v x
  have hr : 0 < r := by dsimp [r,root]; positivity
  have hs := sq_sqrt (show 0 ≤ v^2+4*x^2 by positivity)
  have he : r^2=v*r+x^2 := by dsimp [r,root]; nlinarith only [hs]
  have hid : 1-(x/r)^2=v/r := by field_simp [hr.ne']; linarith
  have ht' : 0 < 1-(x/r)^2 := hid ▸ div_pos hv hr
  have ht : x/r ∈ Ioo (-1:ℝ) 1 := by
    constructor
    · nlinarith [sq_nonneg (x/r+1)]
    · nlinarith [sq_nonneg (x/r-1)]
  have he' : x*(1-(x/r)^2)=v*(x/r) := by rw [hid]; ring
  refine ⟨ht,(greatest_at_stationary hv ht he').csSup_eq.trans ?_⟩
  change reward v x (x/r) = r-v-v/2*log (r/v)
  have hx : x*(x/r)=r-v := by field_simp [hr.ne']; linarith
  rw [reward,hx,hid,log_div hv.ne' hr.ne',log_div hr.ne' hv.ne']
  ring

private theorem envelope_attains {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ∃ t ∈ Ioo (-1:ℝ) 1, reward v x t = envelope v x := by
  let r := root v x
  have ht := (optimizer hv x).1
  have hs := sq_sqrt (show 0 ≤ v^2+4*x^2 by positivity)
  have hr : 0 < r := by dsimp [r,root]; positivity
  have he : r^2=v*r+x^2 := by dsimp [r,root]; nlinarith only [hs]
  have hid : 1-(x/r)^2=v/r := by field_simp [hr.ne']; linarith
  have he' : x*(1-(x/r)^2)=v*(x/r) := by rw [hid]; ring
  exact ⟨x/r,ht,(greatest_at_stationary hv ht he').csSup_eq.symm⟩

private theorem reward_le_envelope {v x t : ℝ} (hv : 0 < v) (ht : t ∈ Ioo (-1:ℝ) 1) :
    reward v x t ≤ envelope v x := by
  have hbound : BddAbove (reward v x '' Ioo (-1:ℝ) 1) := by
    refine ⟨|x|,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    have hl := log_nonpos (angular_pos hs).le (show 1-s^2 ≤ 1 by linarith [sq_nonneg s])
    have hm : x*s ≤ |x| := calc
      _ ≤ |x*s| := le_abs_self _
      _ = |x| * |s| := abs_mul _ _
      _ ≤ |x| := mul_le_of_le_one_right (abs_nonneg x) (abs_le.mpr ⟨hs.1.le,hs.2.le⟩)
    unfold reward
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ v/2 by positivity) hl]
  exact le_csSup hbound ⟨t,ht,rfl⟩

private theorem best_square {v y s : ℝ} (hv : 0 < v) (hs : 0 ≤ s) (hs' : s < 1) :
    y*s+v*log (1-s) ≤ 2*positiveCost v y := by
  have hp := sub_pos.mpr hs'
  by_cases hy : v < y
  · have hy' := hv.trans hy
    have hl := log_le_sub_one_of_pos (mul_pos hp (div_pos hy' hv))
    rw [log_mul hp.ne' (div_pos hy' hv).ne'] at hl
    have he : v*((1-s)*(y/v)-1)=y*(1-s)-v := by field_simp
    rw [positiveCost,ite_eq_left hy]
    linarith [mul_le_mul_of_nonneg_left hl hv.le]
  · have hl := log_le_sub_one_of_pos hp
    rw [positiveCost,ite_eq_right hy]
    linarith [mul_le_mul_of_nonneg_left hl hv.le, mul_le_mul_of_nonneg_right (le_of_not_gt hy) hs]

private theorem nominal_lower (W : ℝ) {v h z B : ℝ} (hv : 0 < v) (hh : 0 < h)
    (hz : 0 ≤ z) (hB : 0 ≤ B) :
    W-positiveCost v (z/h) ≤ nominal W v h z B := by
  obtain ⟨t,ht,he⟩ := envelope_attains hv (√(B*z))
  rw [nominal,← he,reward,Real.sqrt_mul hB]
  have ha := best_square (y := z/h) hv (sq_nonneg t) (sub_pos.mp (angular_pos ht))
  have hs : 2*√B*√z*t ≤ B*h+(z/h)*t^2 := by
    apply (mul_le_mul_iff_left₀ hh).mp
    have hz' := sq_sqrt hz
    have hb' := sq_sqrt hB
    have heq : z/h*t^2*h=z*t^2 := by field_simp
    nlinarith only [sq_nonneg (h*√B-√z*t), congrArg (fun r : ℝ => r*h^2) hb',
      congrArg (fun r : ℝ => r*t^2) hz',heq]
  linarith only [ha,hs]

/-- At fixed diagnostics, the exact minimizer over all squared bias lengths
is (z-vh)₊/h². The minimum agrees with the profiled-face formula. -/
theorem profiled (W : ℝ) {v h z : ℝ} (hv : 0 < v) (hh : 0 < h) (hz : 0 ≤ z) :
    let B := max (z-v*h) 0 / h^2
    nominal W v h z B = W-positiveCost v (z/h) ∧
    IsLeast (nominal W v h z '' Ici 0) (W-positiveCost v (z/h)) := by
  let B := max (z-v*h) 0 / h^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have lower := nominal_lower W hv hh hz hB
  have eqv : nominal W v h z B = W-positiveCost v (z/h) := by
    apply le_antisymm _ lower
    by_cases hcase : v*h < z
    · have hpos : 0 < z := (mul_pos hv hh).trans hcase
      let t := √(1-v*h/z)
      have ht0 : 0 ≤ t := sqrt_nonneg _
      have ht2 : t^2=1-v*h/z := sq_sqrt (by linarith [(div_lt_one hpos).mpr hcase])
      have ht : t ∈ Ioo (-1:ℝ) 1 := by
        constructor
        · linarith
        · nlinarith only [ht2,div_pos (mul_pos hv hh) hpos, sq_nonneg (t-1)]
      have hB' : B = (z-v*h)/h^2 := by dsimp [B]; rw [max_eq_left (sub_nonneg.mpr hcase.le)]
      have hx : √(B*z)=z/h*t := by
        apply (sqrt_eq_iff_eq_sq (mul_nonneg hB hz) (mul_nonneg (div_nonneg hz hh.le) ht0)).mpr
        rw [mul_pow,ht2,hB']
        field_simp
      have hl : 1-t^2 = v/(z/h) := by rw [ht2]; field_simp; ring
      have ha := reward_le_envelope (x := √(B*z)) hv ht
      rw [reward,hx,hl,log_div hv.ne' (div_pos hpos hh).ne'] at ha
      rw [nominal,positiveCost,ite_eq_left ((lt_div_iff₀ hh).mpr hcase),
        log_div (div_pos hpos hh).ne' hv.ne']
      have hx' : z/h*t*t = z/h-v := by rw [mul_assoc, ← sq,ht2]; field_simp
      have hb : B*h = z/h-v := by rw [hB']; field_simp
      rw [hx]
      linarith only [ha,hx',hb]
    · have hb : B=0 := by dsimp [B]; rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hcase))]; simp
      have hzv : ¬ v < z/h := fun h' => hcase ((lt_div_iff₀ hh).mp h')
      have henv := (greatest_at_stationary (x := 0) (t := 0) hv (by constructor <;> norm_num) (by ring)).csSup_eq
      change envelope v 0 = reward v 0 0 at henv
      simp [hb,nominal,positiveCost, hzv, henv, reward]
  exact ⟨eqv,⟨⟨B,hB,eqv⟩,fun _ ⟨b,hb,he⟩ => he ▸ nominal_lower W hv hh hz hb⟩⟩

end
end ConfidenceBalls.Angular
