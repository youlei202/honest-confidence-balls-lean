module

public import ConfidenceBalls.SingleLimit
public import ConfidenceBalls.SingleUpperRule

/-! Asymptotic widths of the measurable two-study rule, both on bounded
bias sequences and uniformly over all bias amplitudes. -/

@[expose] public section

namespace ConfidenceBalls.SingleUpper

open MeasureTheory ProbabilityTheory Real Set Filter OneSource
open scoped ENNReal Topology

noncomputable section

theorem levels_tendsto :
    Tendsto jointLevel atTop (𝓝 1) ∧ Tendsto diagLevel atTop (𝓝 1) := by
  have hplus : Tendsto (fun x : ℝ => 1+x) atTop atTop := by
    apply tendsto_atTop.2
    intro y
    filter_upwards [eventually_ge_atTop (y-1)] with x hx using by linarith
  have hx : Tendsto (fun x : ℝ => 2*(1+x)) atTop atTop := hplus.const_mul_atTop (by norm_num)
  have hl : Tendsto (fun x : ℝ => log (2*(1+x))/x) atTop (𝓝 0) := by
    convert (tendsto_pow_log_div_mul_add_atTop (1/2) (-1) 1 (by norm_num)).comp hx using 1
    funext x
    simp
  have hrec : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (·⁻¹) atTop (𝓝 (0:ℝ)))
  have ht : Tendsto tilt atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).sub (hrec.comp hplus)
    simp only [sub_zero] at this
    apply this.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    dsimp [tilt,Function.comp_def]
    field_simp
    ring
  have hd : Tendsto (fun x : ℝ => log 2/x) atTop (𝓝 0) := by
    simpa [one_div,div_eq_mul_inv] using hrec.const_mul (log 2)
  constructor
  · have hn := ((tendsto_const_nhds (x := (1:ℝ))).add hd).add (hl.const_mul 3)
    have h := hn.div ht one_ne_zero
    simp only [add_zero,mul_zero,div_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    dsimp [jointLevel,tilt]
    field_simp
  · unfold diagLevel
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add hd

private theorem dim_limits (k : ℕ → ℕ) {L : ℕ → ℝ} {τ : ℝ} (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n => ((k n+1:ℕ):ℝ)/L n) atTop (𝓝 τ)) :
    Tendsto (fun n => (k n:ℝ)/L n) atTop (𝓝 τ) ∧
    ∀ᶠ n in atTop, (k n:ℝ)/L n ≤ ((k n+1:ℕ):ℝ)/L n := by
  have hrec := tendsto_inv_atTop_zero.comp hL
  constructor
  · simpa [Nat.cast_add,Nat.cast_one,add_div,Function.comp_def,one_div] using hd.sub hrec
  · filter_upwards [hL.eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (by norm_num) hn.le

private theorem width_le {k : ℕ} {L B w : ℝ} (hw : 0 ≤ w)
    (h : ∀ S : Gram, PD S → splitCost (((k+1:ℕ):ℝ)/L) (k/L) S ≤ jointLevel L →
      diagnostic S ≤ 2*Radial.upperRadius (((k+1:ℕ):ℝ)/L) (B/2) (diagLevel L)+1/L →
      value S ≤ w) : widthSq k L B ≤ w := by
  unfold widthSq finiteValue
  apply Real.sSup_le _ hw
  rintro z ⟨S,hS,hcost,ht,rfl⟩
  exact h S hS hcost ht.le

theorem width_bounded (k : ℕ → ℕ) {L B : ℕ → ℝ} {τ b w : ℝ}
    (hL : Tendsto L atTop atTop) (hτ : 0 < τ)
    (hd : Tendsto (fun n => ((k n+1:ℕ):ℝ)/L n) atTop (𝓝 τ))
    (hb : 0 ≤ b) (hB : Tendsto B atTop (𝓝 b)) (hn : ∀ᶠ n in atTop, 0 ≤ B n)
    (hw : profile τ b < w) : ∀ᶠ n in atTop, widthSq (k n) (L n) (B n) < w := by
  obtain ⟨v,hv,hv'⟩ := exists_between hw
  have hpos : 0 ≤ v := by
    have h := (profile_strictMono hτ).monotoneOn (show 0 ∈ Ici (0:ℝ) from le_rfl) hb hb
    linarith [trusted_gt hτ,zero_bias_gap hτ]
  obtain ⟨ha',haa⟩ := dim_limits k hL hd
  have h := finite_upper_limit hτ hb hd ha' (levels_tendsto.1.comp hL) hB
    (levels_tendsto.2.comp hL) (by simpa [one_div] using tendsto_inv_atTop_zero.comp hL)
    hn haa hv
  filter_upwards [h] with n hn'
  exact (width_le hpos (fun S hS hc ht => (hn' S hS hc (by simpa only [Function.comp_apply,one_div] using ht)).le)).trans_lt hv'

theorem width_unrestricted (k : ℕ → ℕ) {L : ℕ → ℝ} {τ w : ℝ}
    (hL : Tendsto L atTop atTop) (hτ : 0 < τ)
    (hd : Tendsto (fun n => ((k n+1:ℕ):ℝ)/L n) atTop (𝓝 τ))
    (hw : trusted τ < w) : ∀ᶠ n in atTop, ∀ B, widthSq (k n) (L n) B < w := by
  obtain ⟨v,hv,hv'⟩ := exists_between hw
  have hpos : 0 ≤ v := by linarith [trusted_gt hτ]
  obtain ⟨ha',haa⟩ := dim_limits k hL hd
  have h := unrestricted_upper_limit hτ ha' (levels_tendsto.1.comp hL) haa hv
  filter_upwards [h] with n hn
  exact fun _ => (width_le hpos (fun S hS hc _ => (hn S hS hc).le)).trans_lt hv'

end
end ConfidenceBalls.SingleUpper
