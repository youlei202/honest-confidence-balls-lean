module

public import ConfidenceBalls.RawShapeRates

/-! Splitting rows for the data-dependent preprocessing preserves both
the ordinary and contact sample-size precision. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

def centerLength (d : ℕ) := 32*d+1
def centerBlocks (d : ℕ) (L : ℝ) : ℕ := ⌈5*L+log (d:ℝ)⌉₊+1
def centerRows (d : ℕ) (L : ℝ) := (2*centerBlocks d L+1)*centerLength d

theorem centerLength_size (d : ℕ) {η : ℝ} (hη : η≤1) : 16*(1+η)*(d:ℝ)≤centerLength d := by
  unfold centerLength
  push_cast
  nlinarith only [mul_nonneg (sub_nonneg.mpr hη) (Nat.cast_nonneg d)]

theorem centerBlocks_size (d : ℕ) (L : ℝ) : 5*L+log (d:ℝ)≤centerBlocks d L :=
  (Nat.le_ceil _).trans (by unfold centerBlocks;exact_mod_cast Nat.le_succ _)

theorem centerRows_bound {d : ℕ} (hd : 0<d) {D L : ℝ} (hL : 1≤L) (hD : (d:ℝ)≤D*L) :
    (centerRows d L:ℝ)≤33*(15+2*D)*L*d := by
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have hlog := log_le_sub_one_of_pos (zero_lt_one.trans_le hd')
  have hk : (2*(centerBlocks d L:ℝ)+1)≤(15+2*D)*L := by
    have hh := Nat.ceil_lt_add_one (by have := log_nonneg hd';positivity : 0≤5*L+log (d:ℝ))
    unfold centerBlocks
    push_cast
    linarith only [hh,hD,hL,hlog]
  have hm : (centerLength d:ℝ)≤33*d := by unfold centerLength;push_cast;linarith
  have H := mul_le_mul hk hm (Nat.cast_nonneg _) ((by positivity : 0≤2*(centerBlocks d L:ℝ)+1).trans hk)
  unfold centerRows
  push_cast
  linarith only [H]

theorem center_weak_fraction {d n : ℕ→ℕ} {L : ℕ→ℝ} {ν D : ℝ} (hν : 0<ν)
    (hL : Tendsto L atTop atTop) (hd₀ : ∀ᶠ i in atTop,0<d i) (hd : ∀ᶠ i in atTop,(d i:ℝ)≤D*L i)
    (hg : Tendsto (fun i => L i*(d i:ℝ)^(1+1/ν)/(n i:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => (centerRows (d i) (L i):ℝ)/(n i:ℝ)) atTop (𝓝 0) := by
  let c := 33*(15+2*D)
  apply squeeze_zero' (Eventually.of_forall (fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _
    (by simpa using hg.const_mul c)
  filter_upwards [hL.eventually_ge_atTop 1,hd₀,hd] with i hl hdi hD
  have H := centerRows_bound hdi hl hD
  have h1 : (1:ℝ)≤d i := by exact_mod_cast hdi
  have hD₀ : 0≤D := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hD) (zero_lt_one.trans_le hl)
  have hc : 0≤c := by dsimp [c];positivity
  have hh := rpow_le_rpow_of_exponent_le h1 (by linarith only [one_div_pos.mpr hν] : (1:ℝ)≤1+1/ν)
  rw [rpow_one] at hh
  have H' := H.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hc (zero_le_one.trans hl)))
  apply (div_le_div_of_nonneg_right H' (Nat.cast_nonneg (n i))).trans_eq
  dsimp [c];ring

theorem center_contact_fraction {d n : ℕ→ℕ} {L : ℕ→ℝ} {s D : ℝ} (hD : 0≤D) (hs : 3≤s)
    (hL : Tendsto L atTop atTop) (hd₀ : ∀ᶠ i in atTop,0<d i) (hd : ∀ᶠ i in atTop,(d i:ℝ)≤D*L i)
    (hg : Tendsto (fun i => (L i)^s/(n i:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => L i*((centerRows (d i) (L i):ℝ)/(n i:ℝ))) atTop (𝓝 0) := by
  let c := 33*(15+2*D)
  have hc : 0≤c := by dsimp [c];positivity
  apply squeeze_zero' _ _ (by simpa using hg.const_mul (c*D))
  · filter_upwards [hL.eventually_ge_atTop 0] with i hi;positivity
  · filter_upwards [hL.eventually_ge_atTop 1,hd₀,hd] with i hl hdi hD'
    have h₀ := zero_le_one.trans hl
    have hh := (centerRows_bound hdi hl hD').trans (mul_le_mul_of_nonneg_left hD' (mul_nonneg hc h₀))
    have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (Nat.cast_nonneg (n i))) h₀
    apply h.trans
    have hpow := rpow_le_rpow_of_exponent_le hl hs
    rw [show (3:ℝ)=(3:ℕ) by norm_num,rpow_natCast] at hpow
    apply le_trans (le_of_eq _) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg (n i))) (mul_nonneg hc hD))
    ring

/-- This limit simultaneously ensures nonempty remaining blocks and
preserves the original sample-size hypothesis when n is replaced by n-k. -/
theorem remaining_ratio {n k : ℕ→ℕ} (hn : ∀ᶠ i in atTop,0<n i)
    (h : Tendsto (fun i => (k i:ℝ)/(n i:ℝ)) atTop (𝓝 0)) :
    (∀ᶠ i in atTop,k i<n i) ∧ Tendsto (fun i => ((n i-k i:ℕ):ℝ)/(n i:ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun i => (n i:ℝ)/((n i-k i:ℕ):ℝ)) atTop (𝓝 1) := by
  have hk : ∀ᶠ i in atTop,k i<n i := by
    filter_upwards [hn,h.eventually_lt_const zero_lt_one] with i hni hi
    have hni' : (0:ℝ)<n i := by exact_mod_cast hni
    exact_mod_cast (show (k i:ℝ)<n i by simpa only [one_mul] using (div_lt_iff₀ hni').1 hi)
  have hN : Tendsto (fun i => ((n i-k i:ℕ):ℝ)/(n i:ℝ)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))).sub h
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hn,hk] with i hni hi
    rw [Nat.cast_sub hi.le]
    field_simp [show (n i:ℝ)≠0 by exact_mod_cast hni.ne']
  refine ⟨hk,hN,?_⟩
  simpa only [inv_div,inv_one] using hN.inv₀ (one_ne_zero : (1:ℝ)≠0)

theorem substitute_remaining {n k : ℕ→ℕ} {x : ℕ→ℝ} (hn : ∀ᶠ i in atTop,0<n i)
    (hk : Tendsto (fun i => (k i:ℝ)/(n i:ℝ)) atTop (𝓝 0))
    (h : Tendsto (fun i => x i/(n i:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => x i/((n i-k i:ℕ):ℝ)) atTop (𝓝 0) := by
  have hr := remaining_ratio hn hk
  apply (show Tendsto (fun i => (x i/(n i:ℝ))*((n i:ℝ)/((n i-k i:ℕ):ℝ))) atTop (𝓝 0) by simpa using h.mul hr.2.2).congr'
  filter_upwards [hn] with i hi
  field_simp [show (n i:ℝ)≠0 by exact_mod_cast hi.ne']

end
end ConfidenceBalls.Raw
