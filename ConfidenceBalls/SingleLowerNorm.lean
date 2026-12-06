module

public import ConfidenceBalls.SingleLowerGaussian
public import ConfidenceBalls.GaussianNorm

/-! Gaussian radial concentration on both sides of the typical norm when
the number of coordinates is asymptotic to τ times the confidence exponent. -/

@[expose] public section

namespace ConfidenceBalls.SingleLower

open Set Metric MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal Topology

noncomputable section

abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin k)

private theorem normSq_zero (k : ℕ) : GaussianNorm.normSq (0 : Fin k → ℝ) = 0 := by
  simp [GaussianNorm.normSq]

private theorem energy_pos {v : ℝ} (hv : 0 < v) (hne : v ≠ 1) : 0 < Radial.energy 1 0 v/2 := by
  simp only [Radial.energy,one_mul,zero_mul,add_zero]
  linarith [log_lt_sub_one_of_pos hv hne]

private theorem central_lower (k : ℕ) {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    (stdGaussian (Vec k)) {z | ‖z‖^2 ≤ k*v} ≤ ENNReal.ofReal (exp (-(k:ℝ)*(Radial.energy 1 0 v/2))) := by
  rw [← map_pi_eq_stdGaussian,Measure.map_apply (by fun_prop)
    (measurableSet_le (by fun_prop) measurable_const)]
  have he := GaussianNorm.lower_tail (0 : Fin k → ℝ) (L := k) (a := 1) (k := 0)
    (u := Radial.energy 1 0 v/2) (by simp) (by simp [normSq_zero]) hv hv' (by ring)
  change (GaussianNorm.law (0 : Fin k → ℝ)) _ ≤ _
  rw [← ofReal_measureReal (μ := GaussianNorm.law (0 : Fin k → ℝ)) (by finiteness)]
  apply ENNReal.ofReal_le_ofReal
  simpa [GaussianNorm.law,Radial.radiusAt,GaussianNorm.normSq,EuclideanSpace.real_norm_sq_eq] using he

private theorem central_upper (k : ℕ) (hk : 0 < k) {v : ℝ} (hv : 1 < v) :
    (stdGaussian (Vec k)) {z | k*v ≤ ‖z‖^2} ≤ ENNReal.ofReal (exp (-(k:ℝ)*(Radial.energy 1 0 v/2))) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  let u := Radial.energy 1 0 v/2
  have hu : 0 < u := energy_pos (by linarith) hv.ne'
  have he := GaussianNorm.upper_tail (0 : Fin k → ℝ) (L := k) (by positivity) hu
  dsimp only at he
  have hr : Radial.upperParam 1 0 u = v := (Radial.existsUnique_upper zero_lt_one (le_refl 0) hu).unique
    (Radial.upper_spec zero_lt_one (le_refl 0) hu) ⟨hv,by dsimp [u]; ring⟩
  have hk' : (k : ℝ) ≠ 0 := by positivity
  simp only [Fintype.card_fin,normSq_zero,div_self hk',zero_div,Radial.upperRadius,hr,
    Radial.radiusAt,one_mul,zero_mul,add_zero] at he
  rw [← map_pi_eq_stdGaussian,Measure.map_apply (by fun_prop)
    (measurableSet_le measurable_const (by fun_prop))]
  change (GaussianNorm.law (0 : Fin k → ℝ)) _ ≤ _
  rw [← ofReal_measureReal (μ := GaussianNorm.law (0 : Fin k → ℝ)) (by finiteness)]
  apply ENNReal.ofReal_le_ofReal
  simpa [GaussianNorm.law,GaussianNorm.normSq,EuclideanSpace.real_norm_sq_eq,u] using he

theorem dimension_tendsto (k : ℕ → ℕ) (L : ℕ → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hL : Tendsto L atTop atTop) (hk : Tendsto (fun n => (k n : ℝ)/L n) atTop (𝓝 τ)) :
    Tendsto (fun n => (k n : ℝ)) atTop atTop := by
  refine (hk.pos_mul_atTop hτ hL).congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ hn.ne'

private theorem exp_dimension (k : ℕ → ℕ) (hk : Tendsto (fun n => (k n:ℝ)) atTop atTop)
    {c : ℝ} (hc : 0 < c) : Tendsto (fun n => ENNReal.ofReal (exp (-(k n:ℝ)*c))) atTop (𝓝 0) := by
  have hr := Real.tendsto_exp_atBot.comp (hk.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  simpa [Function.comp_def,mul_comm] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr

theorem norm_lower_concentration (k : ℕ → ℕ) (L : ℕ → ℝ) {τ σ w : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hw : w < σ)
    (hL : Tendsto L atTop atTop) (hk : Tendsto (fun n => (k n : ℝ)/L n) atTop (𝓝 τ)) :
    Tendsto (fun n => normalScale (E := Vec (k n)) √(σ/τ) {z | ‖z‖^2 ≤ w*L n}) atTop (𝓝 0) := by
  obtain ⟨v,hv,hv'⟩ := exists_between (show max (w/σ) 0 < 1 from max_lt ((div_lt_one hσ).mpr hw) zero_lt_one)
  have hv0 : 0 < v := (le_max_right _ _).trans_lt hv
  have hcmp : w < σ*v := by nlinarith [(div_lt_iff₀ hσ).mp ((le_max_left _ _).trans_lt hv)]
  have hlim : Tendsto (fun n => (k n : ℝ)/L n * (σ/τ*v)) atTop (𝓝 (σ*v)) := by
    convert hk.mul_const (σ/τ*v) using 1
    field_simp
  have he := exp_dimension k (dimension_tendsto k L hτ hL hk) (energy_pos hv0 hv'.ne)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hlim.eventually (lt_mem_nhds hcmp),hL.eventually_gt_atTop 0] with n hn hLn
  apply le_trans _ (central_lower (k n) hv0 hv')
  rw [normalScale,Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  apply measure_mono
  intro z hz
  change ‖√(σ/τ)•z‖^2 ≤ w*L n at hz
  rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt (div_nonneg hσ.le hτ.le)] at hz
  have hdiv (a : ℝ) : (k n:ℝ)/L n*a*L n=(k n:ℝ)*a := by field_simp
  have hh := mul_lt_mul_of_pos_right (show w < (k n:ℝ)/L n*(σ/τ*v) from hn) hLn
  rw [hdiv] at hh
  change ‖z‖^2 ≤ (k n:ℝ)*v
  exact (le_of_mul_le_mul_left ((hz.trans hh.le).trans_eq (by ring)) (div_pos hσ hτ))

theorem norm_upper_concentration (k : ℕ → ℕ) (L : ℕ → ℝ) {τ σ w : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hw : σ < w)
    (hL : Tendsto L atTop atTop) (hk : Tendsto (fun n => (k n : ℝ)/L n) atTop (𝓝 τ)) :
    Tendsto (fun n => normalScale (E := Vec (k n)) √(σ/τ) {z | w*L n ≤ ‖z‖^2}) atTop (𝓝 0) := by
  obtain ⟨v,hv,hv'⟩ := exists_between ((one_lt_div hσ).mpr hw)
  have hv0 : 0 < v := zero_lt_one.trans hv
  have hcmp : σ*v < w := by nlinarith [(lt_div_iff₀ hσ).mp hv']
  have hlim : Tendsto (fun n => (k n : ℝ)/L n * (σ/τ*v)) atTop (𝓝 (σ*v)) := by
    convert hk.mul_const (σ/τ*v) using 1
    field_simp
  have hkInf := dimension_tendsto k L hτ hL hk
  have he := exp_dimension k hkInf (energy_pos hv0 hv.ne')
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hlim.eventually (gt_mem_nhds hcmp),hL.eventually_gt_atTop 0,hkInf.eventually_gt_atTop 0] with n hn hLn hkn
  apply le_trans _ (central_upper (k n) (by exact_mod_cast hkn) hv)
  rw [normalScale,Measure.map_apply (by fun_prop) (measurableSet_le measurable_const (by fun_prop))]
  apply measure_mono
  intro z hz
  change w*L n ≤ ‖√(σ/τ)•z‖^2 at hz
  rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt (div_nonneg hσ.le hτ.le)] at hz
  have hdiv (a : ℝ) : (k n:ℝ)/L n*a*L n=(k n:ℝ)*a := by field_simp
  have hh := mul_lt_mul_of_pos_right (show (k n:ℝ)/L n*(σ/τ*v) < w from hn) hLn
  rw [hdiv] at hh
  change (k n:ℝ)*v ≤ ‖z‖^2
  exact (le_of_mul_le_mul_left ((show (σ/τ)*((k n:ℝ)*v)=(k n:ℝ)*(σ/τ*v) by ring).le.trans (hh.le.trans hz)) (div_pos hσ hτ))

end
end ConfidenceBalls.SingleLower
