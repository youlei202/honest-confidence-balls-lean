module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

/-! The Legendre transform and upper root for the squared noncentral Gaussian norm.
The direction of the tilt is unrestricted below one half. -/

namespace ConfidenceBalls.Radial

open Set Real
open scoped NNReal

noncomputable section

def tilt (a k w h : ℝ) : ℝ :=
  h * w + a / 2 * log (1 - 2*h) - k * h / (1 - 2*h)

def rate (a k w : ℝ) : ℝ := sSup (tilt a k w '' Iio (1/2))
def energy (a k v : ℝ) : ℝ := a * (v-1-log v) + k*(v-1)^2
def radiusAt (a k v : ℝ) : ℝ := a*v + k*v^2
def optimalTilt (v : ℝ) : ℝ := (1-v⁻¹)/2

private theorem log_slack {r : ℝ} (hr : 0 < r) : 0 ≤ r-1-log r := by
  linarith [log_le_sub_one_of_pos hr]

theorem optimalTilt_lt {v : ℝ} (hv : 0 < v) : optimalTilt v < 1 / 2 := by
  unfold optimalTilt
  linarith [inv_pos.mpr hv]

theorem tilt_at_root {a k v : ℝ} (hv : 0 < v) :
    tilt a k (radiusAt a k v) (optimalTilt v) = energy a k v / 2 := by
  have he : 1 - 2 * optimalTilt v = v⁻¹ := by unfold optimalTilt; ring
  rw [tilt, he, log_inv, optimalTilt, radiusAt, energy]
  field_simp
  ring

/-- The nonnegative gap in the Legendre optimization, including the displacement term. -/
theorem tilt_gap {a k v h : ℝ} (hv : 0 < v) (hh : h < 1/2) :
    let r := v*(1-2*h)
    tilt a k (radiusAt a k v) (optimalTilt v) - tilt a k (radiusAt a k v) h =
      a/2 * (r-1-log r) + k*v/2 * (r-1)^2/r := by
  dsimp only
  have hb : 0 < 1-2*h := by linarith
  rw [tilt_at_root hv, log_mul hv.ne' hb.ne', tilt, energy, radiusAt]
  field_simp
  ring

theorem tilt_greatest {a k v : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hv : 0 < v) :
    IsGreatest (tilt a k (radiusAt a k v) '' Iio (1/2)) (energy a k v/2) := by
  refine ⟨⟨optimalTilt v, optimalTilt_lt hv, tilt_at_root hv⟩, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  have hb : 0 < 1 - 2*h := by change h < 1/2 at hh; linarith
  have hs := log_slack (mul_pos hv hb)
  have he := tilt_gap (a := a) (k := k) hv hh
  dsimp only at he
  rw [tilt_at_root hv] at he
  have : 0 ≤ a/2 * (v*(1-2*h)-1-log (v*(1-2*h))) +
      k*v/2 * (v*(1-2*h)-1)^2/(v*(1-2*h)) := by positivity
  linarith

theorem rate_at_root {a k v : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hv : 0 < v) :
    rate a k (radiusAt a k v) = energy a k v / 2 :=
  (tilt_greatest ha hk hv).csSup_eq

theorem exists_radial_param {a k w : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hw : 0 < w) :
    ∃ v > 0, radiusAt a k v = w := by
  have hdiv := div_pos hw ha
  have hc : Continuous (radiusAt a k) := by unfold radiusAt; fun_prop
  have hmem : w ∈ Icc (radiusAt a k 0) (radiusAt a k (w/a)) := by
    constructor
    · simpa [radiusAt] using hw.le
    · unfold radiusAt
      have he : a * (w/a) = w := by field_simp
      rw [he]
      exact le_add_of_nonneg_right (by positivity)
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc hdiv.le hc.continuousOn hmem
  refine ⟨v,lt_of_le_of_ne hv.1 ?_,he⟩
  rintro rfl
  simp [radiusAt] at he
  linarith

theorem tilt_le_rate {a k w h : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hw : 0 < w)
    (hh : h < 1/2) : tilt a k w h ≤ rate a k w := by
  obtain ⟨v, hv, rfl⟩ := exists_radial_param ha hk hw
  rw [rate_at_root ha hk hv]
  exact (tilt_greatest ha hk hv).2 ⟨h, hh, rfl⟩

theorem rate_nonneg {a k w : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hw : 0 < w) :
    0 ≤ rate a k w := by
  simpa [tilt] using tilt_le_rate (h := 0) ha hk hw (by norm_num)

theorem central_rate {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    rate a 0 w = (w-a-a*log (w/a))/2 := by
  have he := rate_at_root ha (k := 0) le_rfl (div_pos hw ha)
  have hr : radiusAt a 0 (w/a) = w := by unfold radiusAt; field_simp; ring
  rw [hr] at he
  rw [he, energy]
  field_simp
  ring

/-- Profiling over every allowed squared bias gives the one-sided central cost. -/
theorem profiled_isLeast {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    IsLeast ((fun k => rate a k w) '' Ici 0)
      (if w < a then (w-a-a*log (w/a))/2 else 0) := by
  split_ifs with h
  · have hv := div_pos hw ha
    have hr : radiusAt a 0 (w/a) = w := by unfold radiusAt; field_simp; ring
    have ht : optimalTilt (w/a) < 0 := by
      unfold optimalTilt
      rw [inv_div]
      have := (one_lt_div hw).mpr h
      linarith
    have he := tilt_at_root (a := a) (k := 0) hv
    rw [hr, ← rate_at_root ha (k := 0) le_rfl hv, hr, central_rate ha hw] at he
    refine ⟨⟨0, (by simp), central_rate ha hw⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    have hc := tilt_le_rate (k := k) ha hk hw (optimalTilt_lt hv)
    have hd : 0 ≤ -(k * optimalTilt (w/a) / (1-2*optimalTilt (w/a))) := by
      apply neg_nonneg.mpr
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk ht.le) (by linarith)
    unfold tilt at hc he
    simp only [zero_mul, zero_div, sub_zero] at he
    change (w-a-a*log (w/a))/2 ≤ rate a k w
    linarith only [he, hc, hd]
  · have hk : 0 ≤ w-a := by linarith
    have he := rate_at_root ha hk (v := 1) zero_lt_one
    have hr : radiusAt a (w-a) 1 = w := by simp [radiusAt]
    rw [hr] at he
    refine ⟨⟨w-a,hk,?_⟩, ?_⟩
    · simpa [energy] using he
    · rintro _ ⟨k,hk',rfl⟩
      exact rate_nonneg ha hk' hw

theorem energy_strictMono {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) :
    StrictMonoOn (energy a k) (Ici 1) := by
  intro x hx y _ hxy
  change 1 ≤ x at hx
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hratio : 1 < y/x := (one_lt_div hx0).mpr hxy
  have hlog := log_lt_sub_one_of_pos (div_pos hy0 hx0) hratio.ne'
  rw [log_div hy0.ne' hx0.ne'] at hlog
  have hrel : y/x - 1 ≤ y - x := by
    have : y/x ≤ y-x+1 := (div_le_iff₀ hx0).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hxy.le)])
    linarith
  have h1 : a*(x-1-log x) < a*(y-1-log y) := by
    exact mul_lt_mul_of_pos_left (by linarith) ha
  have h2 : (x-1)^2 ≤ (y-1)^2 := by nlinarith [sq_nonneg (y-x), mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hxy.le)]
  exact add_lt_add_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h2 hk)

theorem existsUnique_upper {a k u : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hu : 0 < u) :
    ∃! v, 1 < v ∧ energy a k v = 2*u := by
  let b := 2*(2*u/a+2)
  have hb : 1 < b := by dsimp [b]; linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<2) hu) ha]
  have hb0 : 0 < b := by linarith
  have hlog := log_le_sub_one_of_pos (div_pos hb0 (by norm_num : (0:ℝ)<2))
  rw [log_div hb0.ne' (by norm_num)] at hlog
  have haux : a*(b/2-2) = 2*u := by dsimp [b]; field_simp; ring
  have hlo : 2*u ≤ energy a k b := by
    have : b/2-2 ≤ b-1-log b := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    unfold energy
    linarith [mul_le_mul_of_nonneg_left this ha.le, mul_nonneg hk (sq_nonneg (b-1))]
  have hc : ContinuousOn (energy a k) (Icc 1 b) := by
    unfold energy
    fun_prop (disch := intro x hx; have := hx.1; change 1 ≤ x at this; linarith)
  have hstart : energy a k 1 = 0 := by simp [energy]
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc hb.le hc (show 2*u ∈ Icc _ _ from ⟨by linarith, hlo⟩)
  have hv1 : 1 < v := lt_of_le_of_ne hv.1 (by rintro rfl; linarith)
  refine ⟨v, ⟨hv1,he⟩, ?_⟩
  intro v' hp
  exact (energy_strictMono ha hk).injOn hp.1.le hv1.le (hp.2.trans he.symm)

/-- Upper-root convention on the statistical domain, totalized outside it. -/
def upperParam (a k u : ℝ) : ℝ := by
  classical
  exact if h : ∃ v, 1 < v ∧ energy a k v = 2*u then h.choose else 1

def upperRadius (a k u : ℝ) : ℝ := radiusAt a k (upperParam a k u)

theorem upper_spec {a k u : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hu : 0 < u) :
    1 < upperParam a k u ∧ energy a k (upperParam a k u) = 2*u := by
  have hex := (existsUnique_upper ha hk hu).exists
  simpa only [upperParam, dite_eq_left hex] using hex.choose_spec

theorem upper_rate {a k u : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hu : 0 < u) :
    rate a k (upperRadius a k u) = u := by
  obtain ⟨hv,he⟩ := upper_spec ha hk hu
  rw [upperRadius, rate_at_root ha hk (by linarith), he]
  ring

theorem upper_gt_mean {a k u : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hu : 0 < u) :
    a + k < upperRadius a k u := by
  have hv := (upper_spec ha hk hu).1
  unfold upperRadius radiusAt
  have h₁ := mul_lt_mul_of_pos_left hv ha
  have h₂ : (1:ℝ) ≤ upperParam a k u ^ 2 := by nlinarith [sq_nonneg (upperParam a k u - 1)]
  linarith [mul_le_mul_of_nonneg_left h₂ hk]

theorem upper_strictMono_bias {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    StrictMonoOn (fun k => upperRadius a k u) (Ici 0) := by
  intro k hk k' hk' hkk
  change 0 ≤ k at hk
  change 0 ≤ k' at hk'
  let v := upperParam a k' u
  let h := optimalTilt v
  obtain ⟨hv,he⟩ := upper_spec ha hk' hu
  change 1 < v at hv
  change energy a k' v = 2*u at he
  have hv0 : 0 < v := by linarith
  have hp : 0 < h := by
    have := (inv_lt_one₀ hv0).mpr hv
    dsimp [h, optimalTilt]
    linarith
  have hs : h < 1/2 := optimalTilt_lt hv0
  have hd : 0 < 1-2*h := by linarith
  have ha' : 0 < upperRadius a k u := by linarith [upper_gt_mean ha hk hu]
  have h₁ := tilt_le_rate ha hk ha' hs
  rw [upper_rate ha hk hu] at h₁
  have h₂ : tilt a k' (upperRadius a k' u) h = u := by
    change tilt a k' (radiusAt a k' v) (optimalTilt v) = u
    rw [tilt_at_root hv0, he]
    ring
  have h₃ : k*h/(1-2*h) < k'*h/(1-2*h) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hkk hp) hd
  unfold tilt at h₁ h₂
  apply lt_of_mul_lt_mul_left (a := h) _ hp.le
  linarith only [h₁,h₂,h₃]

private theorem param_le_central {a k u : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hu : 0 < u) :
    upperParam a k u ≤ upperParam a 0 u := by
  obtain ⟨hv,he⟩ := upper_spec ha hk hu
  obtain ⟨hv',he'⟩ := upper_spec ha (k := 0) le_rfl hu
  by_contra! h
  have ht := energy_strictMono ha (k := 0) le_rfl hv'.le hv.le h
  rw [he'] at ht
  unfold energy at he ht
  linarith [mul_nonneg hk (sq_nonneg (upperParam a k u-1))]

private theorem upper_increment {a k k' u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hk : 0 ≤ k) (hle : k ≤ k') :
    upperRadius a k' u-upperRadius a k u ≤ upperParam a 0 u*(k'-k) := by
  have hk' := hk.trans hle
  let v := upperParam a k u
  let h := optimalTilt v
  obtain ⟨hv,he⟩ := upper_spec ha hk hu
  change 1 < v at hv
  change energy a k v = _ at he
  have hv0 : 0 < v := by linarith
  have hh : 0 < h := by dsimp [h,optimalTilt]; linarith [(inv_lt_one₀ hv0).mpr hv]
  have hden : 1-2*h = v⁻¹ := by dsimp [h, optimalTilt]; ring
  have h₁ := tilt_le_rate ha hk' (w := upperRadius a k' u)
    (by linarith [upper_gt_mean ha hk' hu]) (optimalTilt_lt hv0)
  rw [upper_rate ha hk' hu] at h₁
  have h₂ : tilt a k (upperRadius a k u) h = u := by
    change tilt a k (radiusAt a k v) (optimalTilt v) = _
    rw [tilt_at_root hv0, he]
    ring
  change tilt a k' (upperRadius a k' u) h ≤ u at h₁
  simp only [tilt, hden, div_inv_eq_mul] at h₁ h₂
  apply le_trans (b := v*(k'-k))
  · apply (mul_le_mul_iff_right₀ hh).mp
    linarith only [h₁,h₂]
  · exact mul_le_mul_of_nonneg_right (param_le_central ha hk hu) (sub_nonneg.mpr hle)

theorem upper_continuous {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    ContinuousOn (fun k => upperRadius a k u) (Ici 0) := by
  let C : ℝ≥0 := ⟨upperParam a 0 u, le_trans zero_le_one (upper_spec ha (k := 0) le_rfl hu).1.le⟩
  apply LipschitzOnWith.continuousOn (K := C)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hC : (C : ℝ) = upperParam a 0 u := rfl
  simp only [Real.dist_eq, hC]
  rcases le_total x y with h | h
  · have hm := (upper_strictMono_bias ha hu).monotoneOn hx hy h
    simpa [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr hm), neg_sub]
      using upper_increment ha hu hx h
  · have hm := (upper_strictMono_bias ha hu).monotoneOn hy hx h
    simpa [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr hm)]
      using upper_increment ha hu hy h

theorem radiusAt_strictMono {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) :
    StrictMonoOn (radiusAt a k) (Ici 0) := by
  intro x hx y _ hxy
  unfold radiusAt
  have hsq : x^2 ≤ y^2 := by
    change 0 ≤ x at hx
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy.le), sq_nonneg (y-x)]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy ha) (mul_le_mul_of_nonneg_left hsq hk)

theorem energy_strictAnti {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) :
    StrictAntiOn (energy a k) (Ioc 0 1) := by
  intro x hx y hy hxy
  have hratio : x/y < 1 := (div_lt_one hy.1).mpr hxy
  have hlog := log_lt_sub_one_of_pos (div_pos hx.1 hy.1) hratio.ne
  rw [log_div hx.1.ne' hy.1.ne'] at hlog
  have hrel : x/y - 1 ≤ x-y := by
    have : x/y ≤ x-y+1 := (div_le_iff₀ hy.1).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hxy.le)])
    linarith
  have h₁ := mul_lt_mul_of_pos_left (show y-1-log y < x-1-log x by linarith) ha
  have h₂ : (y-1)^2 ≤ (x-1)^2 := by nlinarith [sq_nonneg (y-x), mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hxy.le)]
  exact add_lt_add_of_lt_of_le h₁ (mul_le_mul_of_nonneg_left h₂ hk)

theorem exists_lower {a k u : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hu : 0 < u) :
    ∃ v, 0 < v ∧ v < 1 ∧ energy a k v = 2*u := by
  let b := exp (-(2*u/a+2))
  have hb : 0 < b := exp_pos _
  have hb1 : b < 1 := by
    apply exp_lt_one_iff.mpr
    linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<2) hu) ha]
  have hstart : energy a k 1 = 0 := by simp [energy]
  have he : 2*u ≤ energy a k b := by
    have hl : log b = -(2*u/a+2) := log_exp _
    unfold energy
    rw [hl]
    have he : a*(2*u/a)=2*u := by field_simp
    linarith [mul_nonneg hk (sq_nonneg (b-1)), mul_pos ha hb]
  have hc : ContinuousOn (energy a k) (Icc b 1) := by
    unfold energy
    fun_prop (disch := intro x hx; exact (hb.trans_le hx.1).ne')
  obtain ⟨v,hv,he'⟩ := intermediate_value_Icc' hb1.le hc
    (show 2*u ∈ Icc _ _ from ⟨by linarith,he⟩)
  exact ⟨v, hb.trans_le hv.1, lt_of_le_of_ne hv.2 (by rintro rfl; linarith), he'⟩

end
end ConfidenceBalls.Radial
