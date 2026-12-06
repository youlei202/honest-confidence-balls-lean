module

public import ConfidenceBalls.GaussianIsotropic
public import ConfidenceBalls.GaussianPowerLimit
public import ConfidenceBalls.SingleLowerNorm

/-! Uniform comparison of all randomized tests between two isotropic
Gaussian laws when the displacement and dimension have strict cost slack. -/

@[expose] public section

namespace ConfidenceBalls.SingleLower

open Set Metric MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal NNReal Topology

noncomputable section

def ee (x : ℝ) := ENNReal.ofReal (exp x)

theorem ee_add (x y : ℝ) : ee (x+y)=ee x*ee y := by
  simp [ee,exp_add,ENNReal.ofReal_mul (exp_nonneg _)]

theorem ee_neg (x : ℝ) : ee (-x)=(ee x)⁻¹ := by
  rw [ee,ee,exp_neg,ENNReal.ofReal_inv_of_pos (exp_pos x)]

theorem ee_zero : ee 0 = 1 := by simp [ee]
theorem ee_pos (x : ℝ) : 0 < ee x := ENNReal.ofReal_pos.mpr (exp_pos _)
theorem ee_ne_top (x : ℝ) : ee x ≠ ⊤ := ENNReal.ofReal_ne_top

theorem ee_vanish (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n => ee (-u*L n)) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp (hL.const_mul_atTop_of_neg (neg_lt_zero.mpr hu))
  simpa [ee,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp he

theorem affine_zero {d : ℕ} (a : ℝ) :
    GaussianIsotropic.affine (0 : Vec d) a = normalScale a := by
  simp [GaussianIsotropic.affine,normalScale]

/-- Every event with exponentially small true probability remains rare
under every tilt within the displacement envelope. The error is uniform
in the test, both means, and the original standard deviation. -/
theorem subcritical_tests (k : ℕ → ℕ) (L : ℕ → ℝ) {τ b r : ℝ} {v : ℝ≥0}
    (hv : 0 < v) (hc : τ*((v:ℝ)-1-log v)/2+b/2 < r)
    (hL : Tendsto L atTop atTop) (hk : Tendsto (fun n => (k n : ℝ)/L n) atTop (𝓝 τ))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ (σ : ℝ) (_ : 0 < σ) (p q : Vec (k n)), ‖q-p‖^2/σ^2 ≤ b*L n →
      ∀ f : Vec (k n) → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
      (∫⁻ x, f x ∂GaussianIsotropic.affine p σ) ≤ C*ee (-r*L n) →
      (∫⁻ x, f x ∂GaussianIsotropic.affine q (σ*√v)) ≤ e n := by
  obtain ⟨z,hz,hzr⟩ := exists_between hc
  obtain ⟨u,hu,huz⟩ := exists_between hz
  obtain ⟨s,hs,hh,hpow⟩ := GaussianPower.choose_power hu
  let e (n : ℕ) := C*ee (-(r-z)*L n)+ee (-(s*(z-u))*L n)
  have he1 := ee_vanish L hL (sub_pos.mpr hzr)
  have he2 := ee_vanish L hL (mul_pos hs (sub_pos.mpr huz))
  refine ⟨e,?_,?_⟩
  · have hm := ENNReal.Tendsto.const_mul he1 (a := C) (Or.inr hC)
    simpa [e] using hm.add he2
  have hlim : Tendsto (fun n => GaussianPower.unitBound v s ((k n:ℝ)/L n) b) atTop
      (𝓝 (GaussianPower.unitBound v s τ b)) := by
    exact (GaussianPower.unitBound_continuous hh.ne' τ b).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (hk.prodMk_nhds tendsto_const_nhds))
  filter_upwards [hlim.eventually_lt_const hpow,hL.eventually_gt_atTop 0] with n hn hLn
  intro σ hσ p q hq f hf hf1 hp
  have hdis : ‖q-p‖^2/σ^2/L n ≤ b := (div_le_iff₀ hLn).mpr hq
  have hbound : GaussianPower.unitBound v s ((k n:ℝ)/L n) (‖q-p‖^2/σ^2/L n) ≤ u := by
    apply le_trans _ hn.le
    unfold GaussianPower.unitBound
    gcongr
  have h := GaussianIsotropic.transfer p q hσ hv hs hh (z*L n) f hf hf1
  apply le_trans h
  change _ ≤ C*ee (-(r-z)*L n)+_
  apply add_le_add
  · calc
      _ ≤ ee (z*L n)*(C*ee (-r*L n)) := mul_le_mul_right hp _
      _ = C*(ee (z*L n)*ee (-r*L n)) := by ac_rfl
      _ = _ := by rw [← ee_add]; congr 2; ring
  · exact GaussianPower.threshold_bound hs hLn (by positivity) hh hbound

end
end ConfidenceBalls.SingleLower
