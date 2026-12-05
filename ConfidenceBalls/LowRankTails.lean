module

public import ConfidenceBalls.GaussianNorm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Gaussian calibration when the noisy rank is small relative to the
confidence exponent. Both estimates use the probability measures themselves. -/

@[expose] public section

namespace ConfidenceBalls.LowRankTails

open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

noncomputable section

/-- Uniform in the rank. The size of the second term is explicit, so the
same proof applies to varying ranks, including rank zero. -/
theorem rank_upper {ι : Type*} [Fintype ι] {L ε : ℝ} (hε : 0 < ε)
    (hrank : (Fintype.card ι : ℝ)*log (2*(1+ε)/ε) ≤ ε*L) :
    (GaussianNorm.law (0 : ι → ℝ)).real
      {x | 2*(1+ε)*L ≤ GaussianNorm.normSq x} ≤ exp (-L) := by
  let v : ℝ≥0 := ⟨2*(1+ε)/ε,by positivity⟩
  have hv : 0 < v := by
    change 0 < 2*(1+ε)/ε
    positivity
  let h := Radial.optimalTilt v
  let ψ := (Fintype.card ι : ℝ)*log (v:ℝ)/2
  have hψ : ψ ≤ ε*L/2 := by
    change (Fintype.card ι : ℝ)*log (2*(1+ε)/ε)/2 ≤ _
    exact div_le_div_of_nonneg_right hrank (by norm_num)
  have hid : h*(2*(1+ε)) = 1+ε/2 := by
    change ((1-(2*(1+ε)/ε)⁻¹)/2)*(2*(1+ε)) = _
    field_simp [show 1+ε ≠ 0 by linarith]
    ring
  have hh : 0 < h := by
    by_contra! hbad
    have := mul_nonpos_of_nonpos_of_nonneg hbad (show 0 ≤ 2*(1+ε) by linarith)
    linarith
  have hm : ∫ x, exp (h*GaussianNorm.normSq x) ∂GaussianNorm.law (0 : ι → ℝ) = exp ψ := by
    simpa [h,ψ,GaussianNorm.normSq] using GaussianNorm.quadratic_moment (0 : ι → ℝ) hv
  have hi : Integrable (fun x => exp (h*GaussianNorm.normSq x)) (GaussianNorm.law (0 : ι → ℝ)) := by
    by_contra hn
    rw [integral_undef hn] at hm
    exact (exp_pos _).ne' hm.symm
  let cut := 2*(1+ε)*L
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (μ := GaussianNorm.law (0 : ι → ℝ)) (f := fun x => exp (h*GaussianNorm.normSq x))
    (ae_of_all _ fun _ => (exp_pos _).le) hi (exp (h*cut))
  rw [hm] at hmk
  have hs : {x : ι → ℝ | cut ≤ GaussianNorm.normSq x} ⊆ {x | exp (h*cut) ≤ exp (h*GaussianNorm.normSq x)} :=
    fun _ hx => exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hh.le)
  calc
    _ ≤ _ := measureReal_mono hs
    _ ≤ exp ψ / exp (h*cut) := (le_div_iff₀ (exp_pos _)).mpr (by simpa [mul_comm] using hmk)
    _ = exp (ψ-h*cut) := (exp_sub _ _).symm
    _ ≤ exp (-L) := by
      apply exp_le_exp.mpr
      dsimp [cut]
      rw [← mul_assoc h, hid]
      linarith

theorem rank_upper_eventually (d : ℕ → ℕ) (L : ℕ → ℝ)
    (hL : ∀ᶠ n in atTop, 0 < L n)
    (hrank : Tendsto (fun n => (d n : ℝ)/L n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (GaussianNorm.law (0 : Fin (d n) → ℝ)).real
      {x | 2*(1+ε)*L n ≤ GaussianNorm.normSq x} ≤ exp (-L n) := by
  have hlim := hrank.mul_const (log (2*(1+ε)/ε))
  rw [zero_mul] at hlim
  filter_upwards [hL, hlim.eventually (gt_mem_nhds hε)] with n hn hratio
  apply rank_upper hε
  simp only [Fintype.card_fin]
  apply (div_le_iff₀ hn).mp
  convert hratio.le using 1
  ring

/-- Integrating one unit of the true Gaussian density suffices for the
lower calibration; no normal-tail asymptotic is postulated. -/
theorem normal_tail_lower {t : ℝ} (ht : 0 ≤ t) :
    (√(2*π))⁻¹ * exp (-(t+1)^2/2) ≤ (gaussianReal 0 1).real (Ici t) := by
  let c := (√(2*π))⁻¹ * exp (-(t+1)^2/2)
  have hc : ∀ x ∈ Icc t (t+1), c ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    dsimp [c,gaussianPDFReal]
    simp only [mul_one,sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    nlinarith [sq_nonneg (t+1-x), mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ x by linarith [hx.1])]
  have hconst : (∫ _ : ℝ in Icc t (t+1), c) = c := by simp
  have hi : c ≤ ∫ x in Icc t (t+1), gaussianPDFReal 0 1 x := by
    rw [← hconst] at ⊢
    exact setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hc
  change c ≤ _
  apply hi.trans
  calc
    _ = (gaussianReal 0 1).real (Icc t (t+1)) := by
      rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0) ≠ 0),
        ENNReal.toReal_ofReal (by exact setIntegral_nonneg measurableSet_Icc fun x _ => gaussianPDFReal_nonneg _ _ x)]
    _ ≤ _ := measureReal_mono Icc_subset_Ici_self

theorem normal_tail_eventually (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n in atTop, exp (-(L n)) <
      (gaussianReal 0 1).real (Ici (√(2*(1-ε)*L n))) := by
  have hlarge := hL.eventually_ge_atTop (8/ε^2)
  have hlog := hL.eventually_gt_atTop ((2*log (√(2*π))+1)/ε)
  filter_upwards [hlarge,hlog] with n hn hm
  let t := √(2*(1-ε)*L n)
  have hn0 : 0 < L n := (by positivity : 0 < 8/ε^2).trans_le hn
  have ht : 0 ≤ t := sqrt_nonneg _
  have ht2 : t^2 = 2*(1-ε)*L n := sq_sqrt (by positivity [sub_pos.mpr he'])
  have ht' : t ≤ ε*L n/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    have h := (div_le_iff₀ (sq_pos_of_pos he)).mp hn
    nlinarith only [ht2, mul_le_mul_of_nonneg_right h hn0.le, mul_nonneg he.le hn0.le]
  have hlog' := (div_lt_iff₀ he).mp hm
  apply lt_of_lt_of_le _ (normal_tail_lower ht)
  rw [← exp_log (sqrt_pos.mpr (by positivity : 0 < 2*π)), ← exp_neg, ← exp_add]
  apply exp_lt_exp.mpr
  nlinarith only [ht2,ht',hlog']

theorem cdf_neg (x : ℝ) :
    (gaussianReal 0 1).real (Iic (-x)) = (gaussianReal 0 1).real (Ici x) := by
  have he : (gaussianReal 0 1).map (fun y : ℝ => -y) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
  conv_lhs => rw [← he]
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext y
  simp

theorem standard_cdf_upper {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real (Iic (-r)) ≤ exp (-(r^2/2)) := by
  have hb := measure_le_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 1) (-r)
    (neg_nonpos.mpr hr) (integrable_exp_mul_gaussianReal (-r))
  rw [mgf_id_gaussianReal, ← exp_add] at hb
  convert hb using 1
  congr 1
  norm_num
  ring

/-- At the shift (1−η)√(2L), the testing budget for the Helly witnesses is
strictly below one. This statement gives the two inputs to the likelihood
comparison directly, without an inverse normal CDF. -/
theorem witness_calibration (d : ℕ → ℕ) (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hrank : Tendsto (fun n => (d n : ℝ)/L n) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∀ᶠ n in atTop, let s := √(2*L n)
      let q := -((1-η/2)*s)
      exp (-(L n)) ≤ (gaussianReal 0 1).real (Iic q) ∧
        ((d n : ℝ)+2)*(gaussianReal 0 1).real (Iic (q+(1-η)*s)) < 1 := by
  let e := 1-(1-η/2)^2
  have he : 0 < e := by dsimp [e]; nlinarith [mul_pos hη (show 0 < 4-η by linarith)]
  have he' : e < 1 := by dsimp [e]; nlinarith [sq_pos_of_pos (show 0 < 1-η/2 by linarith)]
  have hc : 0 < η^2/4 := by positivity
  have hsmall := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) _ hc).comp hL).const_mul 2
  simp only [Function.comp_apply, Real.rpow_one, mul_zero] at hsmall
  filter_upwards [normal_tail_eventually L hL he he',hL.eventually_ge_atTop 2,
    hrank.eventually (gt_mem_nhds zero_lt_one),hsmall.eventually (gt_mem_nhds zero_lt_one)]
      with n hn hL' hd hsum
  dsimp only
  let s := √(2*L n)
  have hL0 : 0 < L n := by linarith
  have hs : 0 ≤ s := sqrt_nonneg _
  have hs2 : s^2=2*L n := sq_sqrt (by linarith)
  have hcoef : 0 < 1-η/2 := by linarith
  have hs' : √(2*(1-e)*L n) = (1-η/2)*s := by
    apply (sqrt_eq_iff_eq_sq (by positivity [sub_pos.mpr he']) (mul_nonneg hcoef.le hs)).mpr
    rw [mul_pow,hs2]
    dsimp [e]
    ring
  rw [hs'] at hn
  change _ ≤ (gaussianReal 0 1).real (Iic (-((1-η/2)*s))) ∧ _
  refine ⟨(cdf_neg _).symm ▸ hn.le,?_⟩
  have hcut : -((1-η/2)*s)+(1-η)*s = -(η*s/2) := by ring
  change ((d n : ℝ)+2)*(gaussianReal 0 1).real (Iic (-((1-η/2)*s)+(1-η)*s)) < _
  rw [hcut]
  have hb := standard_cdf_upper (show 0 ≤ η*s/2 by positivity)
  have heq : -((η*s/2)^2/2) = -(η^2/4)*L n := by rw [div_pow,mul_pow,hs2]; ring
  rw [heq] at hb
  have hdim := (div_lt_one hL0).mp hd
  calc
    _ ≤ (2*L n)*exp (-(η^2/4)*L n) := mul_le_mul (by linarith) hb measureReal_nonneg (by positivity)
    _ < 1 := by simpa [mul_assoc] using hsum

end
end ConfidenceBalls.LowRankTails
