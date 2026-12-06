module

public import ConfidenceBalls.TraceQuantile

/-! Continuity of the actual Gaussian upper quantile under relative
perturbations of its confidence exponent, along arbitrary triangular arrays. -/

@[expose] public section

namespace ConfidenceBalls.TraceQuantile

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- At the defining quantile itself the strict outer tail meets its
budget. This right-continuity argument also permits atomic laws. -/
theorem quantile_tail (a m : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hA : ∃ i, 0 < a i) {b L : ℝ}
    (hb : 0 ≤ b) (hL : 0 < L) :
    (GaussianNorm.law m).real {x | quantile a m b L < b+Spectral.squared a x} ≤ exp (-L) := by
  let μ := GaussianNorm.law m
  let q := quantile a m b L
  let T (n : ℕ) := {x : ι → ℝ | q+1/(n+1 : ℝ) < b+Spectral.squared a x}
  have ht (n : ℕ) : μ (T n) ≤ ENNReal.ofReal (exp (-L)) := by
    let C := {r : ℝ | 0 ≤ r ∧ μ.real {x | r < b+Spectral.squared a x} ≤ exp (-L)}
    have hc : C.Nonempty := ⟨bound a m b L,(bound_pos a m ha hA hb hL).le,bound_tail a m ha hA b hL⟩
    have hq : sInf C < q+1/(n+1 : ℝ) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨r,hr,hlt⟩ := exists_lt_of_csInf_lt hc hq
    have h := (measureReal_mono (μ := μ) (s₁ := T n)
      (s₂ := {x | r < b+Spectral.squared a x}) fun _ hx => hlt.trans hx).trans hr.2
    exact (ofReal_measureReal (by finiteness)).symm.le.trans (ENNReal.ofReal_le_ofReal h)
  have hmono : Monotone T := by
    intro i j hij x hx
    change q+1/(j+1 : ℝ) < b+Spectral.squared a x
    change q+1/(i+1 : ℝ) < b+Spectral.squared a x at hx
    apply lt_of_le_of_lt _ hx
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hunion : (⋃ n, T n) = {x | q < b+Spectral.squared a x} := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact (lt_add_of_pos_right _ (by positivity : 0<1/(n+1:ℝ))).trans hn
    · intro hx
      have hh : Tendsto (fun n : ℕ => q+1/(n+1:ℝ)) atTop (𝓝 q) := by
        simpa using (tendsto_const_nhds (x := q)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      obtain ⟨n,hn⟩ := (hh.eventually_lt_const hx).exists
      exact mem_iUnion.mpr ⟨n,hn⟩
  have H : μ {x | q < b+Spectral.squared a x} ≤ ENNReal.ofReal (exp (-L)) := by
    rw [← hunion,hmono.measure_iUnion]
    exact iSup_le ht
  simpa only [measureReal_def,ENNReal.toReal_ofReal (exp_nonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top H

private theorem compare_levels (a m : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hA : ∃ i, 0 < a i) {b l L : ℝ}
    (hb : 0 ≤ b) (hl : 0 < l) (hL : 0 < L) :
    min 1 (l/L)*bound a m b L ≤ bound a m b l ∧
    bound a m b l ≤ max 1 (l/L)*bound a m b L := by
  by_cases hh : l ≤ L
  · have hrat := (div_le_one hL).mpr hh
    rw [min_eq_right hrat,max_eq_left hrat,one_mul]
    exact ⟨by simpa only [div_mul_cancel₀ _ hL.ne'] using
      scaled_bound a m ha hA hb hL (div_pos hl hL) hrat,bound_mono a m ha hA b hl hh⟩
  · have hhi := le_of_lt (lt_of_not_ge hh)
    have hrat := (one_le_div hL).mpr hhi
    rw [min_eq_left hrat,max_eq_right hrat,one_mul]
    refine ⟨bound_mono a m ha hA b hL hhi,?_⟩
    have h := scaled_bound a m ha hA hb hl (div_pos hL hl) ((div_le_one hl).mpr hhi)
    rw [div_mul_cancel₀ _ hl.ne'] at h
    apply le_of_mul_le_mul_left _ (div_pos hL hl)
    rw [← mul_assoc,div_mul_div_cancel₀ hl.ne',div_self hL.ne',one_mul]
    exact h

variable (I : ℕ → Type*) [∀ n, Fintype (I n)]
    (a m : (n : ℕ) → I n → ℝ) (b : ℕ → ℝ)
    (ha : ∀ n i, 0 ≤ a n i) (hA : ∀ n, ∃ i, 0 < a n i) (hb : ∀ n, 0 ≤ b n)

include ha hA hb

theorem quantile_asymptotic (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => quantile (a n) (m n) (b n) (L n)/bound (a n) (m n) (b n) (L n))
      atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨v,hv,hv'⟩ := exists_between (show max l 0 < 1 from max_lt hl zero_lt_one)
    let e := 1-v
    have he : 0<e := sub_pos.mpr hv'
    have he' : e < 1 := by dsimp [e]; linarith [(le_max_right l 0).trans_lt hv]
    obtain ⟨K,hK,h⟩ := uniform_sandwich he he'
    filter_upwards [hL.eventually_ge_atTop K] with n hn
    have hp := bound_pos (a n) (m n) (ha n) (hA n) (hb n) (hK.trans_le hn)
    apply (lt_div_iff₀ hp).mpr
    have hs := (h (a n) (m n) (ha n) (hA n) (hb n) hn).1
    exact (mul_lt_mul_of_pos_right (show l<1-e by dsimp [e]; linarith [(le_max_left l 0).trans_lt hv]) hp).trans_le hs
  · intro u hu
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    exact ((div_le_one (bound_pos _ _ (ha n) (hA n) (hb n) hn)).mpr
      (quantile_upper _ _ (ha n) (hA n) (hb n) hn)).trans_lt hu

/-- Dimensions, spectra and displacements may all vary. Both quantiles
refer to the same distribution at each index. -/
theorem level_stability (L L' : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hr : Tendsto (fun n => L' n/L n) atTop (𝓝 1)) :
    Tendsto (fun n => quantile (a n) (m n) (b n) (L' n)/quantile (a n) (m n) (b n) (L n))
      atTop (𝓝 1) := by
  have hL' : Tendsto L' atTop atTop := by
    refine (hr.pos_mul_atTop zero_lt_one hL).congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  let u (l : ℕ → ℝ) (n : ℕ) := bound (a n) (m n) (b n) (l n)
  let q (l : ℕ → ℝ) (n : ℕ) := quantile (a n) (m n) (b n) (l n)
  have hlow : Tendsto (fun n => min 1 (L' n/L n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).min hr
  have hhi : Tendsto (fun n => max 1 (L' n/L n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).max hr
  have hdiv : Tendsto (fun n => u L' n/u L n) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhi
    · filter_upwards [hL.eventually_gt_atTop 0,hL'.eventually_gt_atTop 0] with n hn hn'
      exact (le_div_iff₀ (bound_pos _ _ (ha n) (hA n) (hb n) hn)).mpr (compare_levels _ _ (ha n) (hA n) (hb n) hn' hn).1
    · filter_upwards [hL.eventually_gt_atTop 0,hL'.eventually_gt_atTop 0] with n hn hn'
      exact (div_le_iff₀ (bound_pos _ _ (ha n) (hA n) (hb n) hn)).mpr (compare_levels _ _ (ha n) (hA n) (hb n) hn' hn).2
  have hq : Tendsto (fun n => q L n/u L n) atTop (𝓝 1) := quantile_asymptotic I a m b ha hA hb L hL
  have hq' : Tendsto (fun n => q L' n/u L' n) atTop (𝓝 1) := quantile_asymptotic I a m b ha hA hb L' hL'
  have ht := ((hq'.mul hdiv).div hq one_ne_zero)
  simp only [one_mul,div_one] at ht
  refine ht.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0,hL'.eventually_gt_atTop 0] with n hn hn'
  have hu : u L n ≠ 0 := (bound_pos _ _ (ha n) (hA n) (hb n) hn).ne'
  have hu' : u L' n ≠ 0 := (bound_pos _ _ (ha n) (hA n) (hb n) hn').ne'
  change (q L' n/u L' n*(u L' n/u L n))/(q L n/u L n)=q L' n/q L n
  by_cases h : q L n=0
  · simp [h]
  · field_simp [hu,hu',h]

end
end ConfidenceBalls.TraceQuantile
