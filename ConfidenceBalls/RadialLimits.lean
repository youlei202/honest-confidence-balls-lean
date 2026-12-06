module

public import ConfidenceBalls.Radial

/-! Continuity of the noncentral Gaussian upper root when dimension,
noncentrality and confidence change together. Strict convex interpolation
at an upper root makes the diagnostic available to a lower-bound witness. -/

@[expose] public section

namespace ConfidenceBalls.Radial

open Filter Real Set
open scoped Topology

noncomputable section

theorem upperParam_tendsto {ι : Type*} {l : Filter ι} {a k u : ι → ℝ} {a₀ k₀ u₀ : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (hk : Tendsto k l (𝓝 k₀)) (hu : Tendsto u l (𝓝 u₀))
    (ha₀ : 0 < a₀) (hk₀ : 0 ≤ k₀) (hu₀ : 0 < u₀) (hkn : ∀ᶠ i in l, 0 ≤ k i) :
    Tendsto (fun i => upperParam (a i) (k i) (u i)) l (𝓝 (upperParam a₀ k₀ u₀)) := by
  let v := upperParam a₀ k₀ u₀
  obtain ⟨hv,he⟩ := upper_spec ha₀ hk₀ hu₀
  change 1 < v at hv
  change energy a₀ k₀ v = 2*u₀ at he
  have hn := (tendsto_order.mp ha).1 0 ha₀
  have hn' := (tendsto_order.mp hu).1 0 hu₀
  have henergy (s : ℝ) : Tendsto (fun i => energy (a i) (k i) s - 2*u i) l
      (𝓝 (energy a₀ k₀ s - 2*u₀)) := by
    unfold energy
    exact ((ha.mul_const _).add (hk.mul_const _)).sub (hu.const_mul 2)
  apply tendsto_order.mpr
  constructor
  · intro s hs
    by_cases h : s ≤ 1
    · filter_upwards [hn,hkn,hn'] with i hi hki hui using h.trans_lt (upper_spec hi hki hui).1
    have hs' := energy_strictMono ha₀ hk₀ (le_of_not_ge h) hv.le hs
    have hneg : energy a₀ k₀ s-2*u₀ < 0 := by linarith
    filter_upwards [hn,hkn,hn',(tendsto_order.mp (henergy s)).2 0 hneg] with i hi hki hui hE
    obtain ⟨hvi,hEi⟩ := upper_spec hi hki hui
    by_contra! hle
    have ht := (energy_strictMono hi hki).monotoneOn hvi.le (le_of_not_ge h) hle
    linarith
  · intro s hs
    have hs' := energy_strictMono ha₀ hk₀ hv.le (hv.trans hs).le hs
    have hpos : 0 < energy a₀ k₀ s-2*u₀ := by linarith
    filter_upwards [hn,hkn,hn',(tendsto_order.mp (henergy s)).1 0 hpos] with i hi hki hui hE
    obtain ⟨hvi,hEi⟩ := upper_spec hi hki hui
    by_contra! hle
    have ht := (energy_strictMono hi hki).monotoneOn (hv.trans hs).le hvi.le hle
    linarith

theorem upperRadius_tendsto {ι : Type*} {l : Filter ι} {a k u : ι → ℝ} {a₀ k₀ u₀ : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (hk : Tendsto k l (𝓝 k₀)) (hu : Tendsto u l (𝓝 u₀))
    (ha₀ : 0 < a₀) (hk₀ : 0 ≤ k₀) (hu₀ : 0 < u₀) (hkn : ∀ᶠ i in l, 0 ≤ k i) :
    Tendsto (fun i => upperRadius (a i) (k i) (u i)) l (𝓝 (upperRadius a₀ k₀ u₀)) := by
  have hv := upperParam_tendsto ha hk hu ha₀ hk₀ hu₀ hkn
  exact (ha.mul hv).add (hk.mul (hv.pow 2))

theorem rate_mean {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) : rate a k (a+k) = 0 := by
  simpa [radiusAt,energy] using rate_at_root ha hk (v := 1) zero_lt_one

theorem rate_mix {a k x y p q : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hx : 0 < x)
    (hy : 0 < y) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1) :
    rate a k (p*x+q*y) ≤ p*rate a k x+q*rate a k y := by
  have hpos : 0 < p*x+q*y := by
    by_cases h : p=0
    · have h' : q=1 := by linarith
      simpa [h,h'] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hp (Ne.symm h)) hx) (mul_nonneg hq hy.le)
  obtain ⟨v,hv,he⟩ := exists_radial_param ha hk hpos
  have hor := tilt_at_root (a := a) (k := k) hv
  rw [← rate_at_root ha hk hv,he] at hor
  rw [← hor]
  let t := optimalTilt v
  have hlin : tilt a k (p*x+q*y) t = p*tilt a k x t + q*tilt a k y t := by
    unfold tilt
    linear_combination -(a/2*log (1-2*t)-k*t/(1-2*t))*hs
  rw [show optimalTilt v = t from rfl,hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (tilt_le_rate ha hk hx (optimalTilt_lt hv)) hp)
    (mul_le_mul_of_nonneg_left (tilt_le_rate ha hk hy (optimalTilt_lt hv)) hq)

end
end ConfidenceBalls.Radial
