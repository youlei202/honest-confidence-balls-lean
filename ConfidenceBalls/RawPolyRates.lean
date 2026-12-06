module

public import ConfidenceBalls.RawTuning

/-! The two sample-size hypotheses imply the required clipping, smoothing,
and displacement rates with explicit deterministic thresholds. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

private theorem range_squared {d : ℕ} {T : ℝ} (hd : 0<d) (hT : 1≤T) :
    (clipRange d T)^2≤36*T^2*(d:ℝ) := by
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have hp := Real.one_le_sqrt.mpr hd'
  have ht := mul_le_mul hT hp zero_le_one (zero_le_one.trans hT)
  have he : clipRange d T≤6*(T*√(d:ℝ)) := by dsimp [clipRange];linarith
  have hg := pow_le_pow_left₀ (by dsimp [clipRange];positivity : 0≤clipRange d T) he 2
  rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg d)] at hg
  nlinarith only [hg]

/-- Weak rates at the explicit threshold determined by
L d^(1+1/ν)/n → 0. -/
theorem weak_rates {d n : ℕ→ℕ} {L η : ℕ→ℝ} {ν K : ℝ} (hν : 0<ν)
    (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop, 0<n i) (hd : ∀ᶠ i in atTop, 0<d i)
    (hη : Tendsto η atTop (𝓝 0)) (hg : Tendsto (fun i => weakGap ν (d i) (n i) (L i)) atTop (𝓝 0)) :
    let T i := weakTuning ν (d i) (n i) (L i)
    let q := 2+ν
    (∀ᶠ i in atTop, 1≤T i) ∧ Tendsto (fun i => clipRoot (d i) (n i) (L i) (T i)) atTop (𝓝 0) ∧
      Tendsto (fun i => clipCovError q K (η i) (T i)) atTop (𝓝 0) ∧
      Tendsto (fun i => clipDisplacement q K (T i) (n i)/√(L i)) atTop (𝓝 0) := by
  let T i := weakTuning ν (d i) (n i) (L i)
  let x i := weakGap ν (d i) (n i) (L i)
  let q := 2+ν
  have hγ : 0<frequencyPower ν := by dsimp [frequencyPower];positivity
  have hκ : 0<tuningPower ν := by dsimp [tuningPower];positivity
  have H : ∀ᶠ i in atTop, 1≤T i ∧ T i^2*(d i:ℝ)*L i/(n i:ℝ)=(x i)^(frequencyPower ν) ∧
      √((n i:ℝ)/L i)*T i^(1-q)=(x i)^(ν/4) ∧ T i^(2-q)≤(x i)^(ν*tuningPower ν) := by
    filter_upwards [hL.eventually_gt_atTop 0,hn,hd,hg.eventually_le_const zero_lt_one] with i hl hni hdi hi
    exact weak_tuning hν (by exact_mod_cast hdi) (by exact_mod_cast hni) hl hi
  refine ⟨H.mono (fun _ h => h.1),?_,?_,?_⟩
  · apply tendsto_eighth
    apply squeeze_zero' _ _ (by simpa using (hg.rpow_const_nhds_zero hγ).const_mul 36)
    · filter_upwards [hL.eventually_gt_atTop 0] with i hi
      positivity
    · filter_upwards [H,hd,hL.eventually_gt_atTop 0] with i hi hdi hl
      rw [← hi.2.1]
      have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (range_squared hdi hi.1) hl.le) (Nat.cast_nonneg (n i))
      change (clipRange (d i) (T i))^2*L i/(n i:ℝ)≤_
      convert h using 1;ring
  · have hh : Tendsto (fun i => T i^(2-q)) atTop (𝓝 0) := by
      exact squeeze_zero' (H.mono fun _ h => rpow_nonneg (zero_le_one.trans h.1) _) (H.mono fun _ h => h.2.2.2)
        (hg.rpow_const_nhds_zero (mul_pos hν hκ))
    change Tendsto (fun i => η i+(2*K+9*K^2)*T i^(2-q)) atTop (𝓝 0)
    simpa using hη.add (hh.const_mul (2*K+9*K^2))
  · apply (show Tendsto (fun i => (3*K)*(x i)^(ν/4)) atTop (𝓝 0) by simpa using (hg.rpow_const_nhds_zero (by positivity : 0<ν/4)).const_mul (3*K)).congr'
    filter_upwards [H] with i hi
    rw [← hi.2.2.1,Real.sqrt_div (Nat.cast_nonneg _),clipDisplacement]
    ring

/-- At contact, L^(10+11/ν)/n → 0 controls the stronger density error
for every sequence d=O(L) in the theorem. -/
theorem strong_rates {d n : ℕ→ℕ} {L η : ℕ→ℝ} {ν K D : ℝ} (hν : 0<ν) (_hD : 0≤D)
    (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop, 0<n i) (hd₀ : ∀ᶠ i in atTop, 0<d i)
    (hd : ∀ᶠ i in atTop, (d i:ℝ)≤D*L i) (hη : Tendsto (fun i => L i*η i) atTop (𝓝 0))
    (hg : Tendsto (fun i => strongGap ν (n i) (L i)) atTop (𝓝 0)) :
    let T i := strongTuning ν (n i) (L i)
    let q := 2+ν
    (∀ᶠ i in atTop, 1≤T i) ∧ Tendsto (fun i => L i*clipRoot (d i) (n i) (L i) (T i)) atTop (𝓝 0) ∧
      Tendsto (fun i => L i*clipCovError q K (η i) (T i)) atTop (𝓝 0) ∧
      Tendsto (fun i => √(L i)*clipDisplacement q K (T i) (n i)) atTop (𝓝 0) := by
  let T i := strongTuning ν (n i) (L i)
  let x i := strongGap ν (n i) (L i)
  let q := 2+ν
  have hγ : 0<frequencyPower ν := by dsimp [frequencyPower];positivity
  have hκ : 0<tuningPower ν := by dsimp [tuningPower];positivity
  have H : ∀ᶠ i in atTop, 1≤T i ∧ T i^2*L i^10/(n i:ℝ)=(x i)^(frequencyPower ν) ∧
      √((n i:ℝ)*L i)*T i^(1-q)=(x i)^(ν/4) ∧ L i*T i^(2-q)≤(x i)^(ν*tuningPower ν) := by
    filter_upwards [hL.eventually_ge_atTop 1,hn,hg.eventually_le_const zero_lt_one] with i hl hni hi
    exact strong_tuning hν (by exact_mod_cast hni) hl hi
  refine ⟨H.mono (fun _ h => h.1),?_,?_,?_⟩
  · have hsize : Tendsto (fun i => (clipRange (d i) (T i))^2*L i^9/(n i:ℝ)) atTop (𝓝 0) := by
      apply squeeze_zero' _ _ (by simpa using (hg.rpow_const_nhds_zero hγ).const_mul (36*D))
      · filter_upwards [hL.eventually_gt_atTop 0] with i hi
        positivity
      · filter_upwards [H,hd,hd₀,hL.eventually_gt_atTop 0] with i hi hdi hd' hl
        rw [← hi.2.1]
        have hprod := (range_squared hd' hi.1).trans (mul_le_mul_of_nonneg_left hdi
          (by positivity : 0≤36*T i^2))
        have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (pow_nonneg hl.le 9)) (Nat.cast_nonneg (n i))
        convert hh using 1;ring
    apply (tendsto_eighth hsize).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with i hl
    rw [clipRoot,eighth_scale hl.le (by positivity)]
    congr 1
    ring
  · have hh : Tendsto (fun i => L i*T i^(2-q)) atTop (𝓝 0) := by
      apply squeeze_zero' _ (H.mono fun _ h => h.2.2.2) (hg.rpow_const_nhds_zero (mul_pos hν hκ))
      filter_upwards [H,hL.eventually_gt_atTop 0] with i hi hl
      exact mul_nonneg hl.le (rpow_nonneg (zero_le_one.trans hi.1) _)
    have hTend : Tendsto (fun i => L i*η i+(2*K+9*K^2)*(L i*T i^(2-q))) atTop (𝓝 0) := by
      simpa using hη.add (hh.const_mul (2*K+9*K^2))
    apply hTend.congr
    intro i
    dsimp [clipCovError]
    ring
  · apply (show Tendsto (fun i => (3*K)*(x i)^(ν/4)) atTop (𝓝 0) by simpa using (hg.rpow_const_nhds_zero (by positivity : 0<ν/4)).const_mul (3*K)).congr'
    filter_upwards [H] with i hi
    rw [← hi.2.2.1,Real.sqrt_mul (Nat.cast_nonneg _),clipDisplacement]
    ring

end
end ConfidenceBalls.Raw
