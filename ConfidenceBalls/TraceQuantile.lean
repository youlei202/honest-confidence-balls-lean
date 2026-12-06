module

public import ConfidenceBalls.TraceQuantileWindow

/-! The squared upper Gaussian quantile and the variational Chernoff
bound have ratio tending to one uniformly in the dimension, covariance
spectrum and displacement. The quantile uses the strict outer tail. -/

@[expose] public section

namespace ConfidenceBalls.TraceQuantile

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

theorem bound_pos (a m : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hA : ∃ i, 0 < a i) {b L : ℝ}
    (hb : 0 ≤ b) (hL : 0 < L) : 0 < bound a m b L := by
  obtain ⟨h,hh,he⟩ := exists_tilt a m ha hA hL
  rw [bound_eq_center a m b hh he]
  have hid := tilt_identity a m hh.2
  have hK := logMoment_nonneg (m := m) ha hh
  have hy : 0 < h*center a m h := by linarith
  exact add_pos_of_nonneg_of_pos hb (pos_of_mul_pos_right hy hh.1.le)

theorem bound_mono (a m : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hA : ∃ i, 0 < a i) (b : ℝ)
    {l L : ℝ} (hl : 0 < l) (hle : l ≤ L) : bound a m b l ≤ bound a m b L := by
  obtain ⟨k,hk,h₁⟩ := exists_tilt a m ha hA hl
  obtain ⟨h,hh,h₂⟩ := exists_tilt a m ha hA (hl.trans_le hle)
  rw [bound_eq_center a m b hk h₁,bound_eq_center a m b hh h₂]
  apply add_le_add_right
  apply le_of_mul_le_mul_left _ hh.1
  linarith [supporting_bound a m hk.2 hh.2,tilt_identity a m hh.2]

theorem bound_tail (a m : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hA : ∃ i, 0 < a i) (b : ℝ)
    {L : ℝ} (hL : 0 < L) :
    (GaussianNorm.law m).real {x | bound a m b L < b+Spectral.squared a x} ≤ exp (-L) := by
  obtain ⟨h,hh,he⟩ := exists_tilt a m ha hA hL
  have hdom (i : ι) : 2*a i < 1/h := (lt_div_iff₀ hh.1).mpr (by linarith [hh.2 i])
  have hz := Spectral.chernoff a m b L (one_div_pos.mpr hh.1) hdom
  rw [one_div_one_div] at hz
  have hid := tilt_identity a m hh.2
  have hx : 1/h*(L+Spectral.logMoment a m h)=center a m h := by
    field_simp [hh.1.ne']
    linarith
  rw [hx] at hz
  rw [bound_eq_center a m b hh he]
  apply le_trans _ hz
  refine measureReal_mono ?_ (by finiteness)
  intro x hx
  change b+center a m h ≤ b+Spectral.squared a x
  exact le_of_lt (show b+center a m h < b+Spectral.squared a x from hx)

theorem quantile_upper (a m : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hA : ∃ i, 0 < a i) {b L : ℝ}
    (hb : 0 ≤ b) (hL : 0 < L) :
    quantile a m b L ≤ bound a m b L := by
  unfold quantile
  apply csInf_le
  · exact ⟨0,fun _ hr => hr.1⟩
  exact ⟨(bound_pos a m ha hA hb hL).le,bound_tail a m ha hA b hL⟩

private theorem tilted_comparison (a m : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {b L ε r h : ℝ}
    (hb : 0 ≤ b) (hε : 0 ≤ ε) (hh : admissible a h) (he : energy a m h=L)
    (hr : r < (1-ε)*bound a m b L) :
    (GaussianNorm.law (standardMean a m h))
      {z | |h*(Spectral.squared a (liftSample a h z)-center a m h)| ≤ ε*L} ≤
      ENNReal.ofReal (exp ((1+ε)*L)) * (GaussianNorm.law m) {x | r < b+Spectral.squared a x} := by
  let Q := GaussianNorm.law (standardMean a m h)
  let A := {x : ι → ℝ | |h*(Spectral.squared a x-center a m h)| ≤ ε*L}
  let P := GaussianNorm.law m
  have hA : MeasurableSet A := measurableSet_le
    (show Measurable (fun x => |h*(Spectral.squared a x-center a m h)|) by fun_prop) measurable_const
  have hm : Measurable (liftSample a h) := by unfold liftSample; fun_prop
  have hid := tilt_identity a m hh.2
  rw [he] at hid
  have hlog := logMoment_nonneg (m := m) ha hh
  have hxpos : L ≤ h*(b+center a m h) := by nlinarith [mul_nonneg hh.1.le hb]
  have hpre : A ⊆ {x | r < b+Spectral.squared a x} := by
    intro x hx
    change |h*(Spectral.squared a x-center a m h)| ≤ ε*L at hx
    have H := (abs_le.mp hx).1
    rw [bound_eq_center a m b hh he] at hr
    apply hr.trans_le
    apply le_of_mul_le_mul_left _ hh.1
    nlinarith [mul_le_mul_of_nonneg_left hxpos hε]
  change Q (liftSample a h ⁻¹' A) ≤ _
  rw [← Measure.map_apply hm hA]
  rw [show Q.map (liftSample a h) = _ from (gaussian_tilt a m hh.2).symm,MeasureTheory.withDensity_apply _ hA]
  calc
    _ ≤ ∫⁻ _ in A, ENNReal.ofReal (exp ((1+ε)*L)) ∂P := by
      apply setLIntegral_mono' hA
      intro x hx
      apply ENNReal.ofReal_le_ofReal ∘ exp_le_exp.mpr
      change |h*(Spectral.squared a x-center a m h)| ≤ ε*L at hx
      have H := (abs_le.mp hx).2
      linarith
    _ = ENNReal.ofReal (exp ((1+ε)*L)) * P A := by simp
    _ ≤ _ := mul_le_mul_right (measure_mono hpre) _

/-- Uniform two-sided quantile comparison for arbitrary finite spectra
and arbitrary displacement. No eigenvalue is bounded away from zero. -/
theorem uniform_sandwich {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ L₀ > 0, ∀ {ι : Type*} [Fintype ι] (a m : ι → ℝ) (_ : ∀ i, 0 ≤ a i) (_ : ∃ i, 0 < a i)
      {b L : ℝ}, 0 ≤ b → L₀ ≤ L →
      (1-ε)*bound a m b L ≤ quantile a m b L ∧ quantile a m b L ≤ bound a m b L := by
  let η := ε/4
  let u := 1-2*η
  let g := 1-(1+η)*u
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η < 1/4 := by dsimp [η]; linarith
  have hu : 0 < u := by dsimp [u]; linarith
  have hu' : u ≤ 1 := by dsimp [u];linarith
  have hg : 0 < g := by dsimp [g,u]; nlinarith [sq_nonneg η]
  obtain ⟨p,hp,M,H⟩ := window_mass hη (by linarith)
  have he : Tendsto (fun x : ℝ => ENNReal.ofReal (exp (-g*x))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hg)))
  obtain ⟨l,hl⟩ := eventually_atTop.1 (he.eventually_lt_const hp)
  let L₀ := max 1 (max l (M/u))
  refine ⟨L₀,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro I _ a m ha hA b L hb hL'
  have hL : 0 < L := (zero_lt_one.trans_le (le_max_left _ _)).trans_le hL'
  have hM : M ≤ u*L := by
    have h : M/u ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL'
    nlinarith [(div_le_iff₀ hu).mp h]
  have hsm := hl L (((le_max_left _ _).trans (le_max_right _ _)).trans hL')
  refine ⟨?_,quantile_upper a m ha hA hb hL⟩
  have hbound := bound_pos a m ha hA hb hL
  unfold quantile
  apply le_csInf
  · exact ⟨bound a m b L,hbound.le,bound_tail a m ha hA b hL⟩
  intro r hr
  by_contra! h
  have hle : (1-ε)*bound a m b L ≤ (1-η)*bound a m b (u*L) := by
    calc
      _ ≤ ((1-η)*u)*bound a m b L := by
        apply mul_le_mul_of_nonneg_right _ hbound.le
        dsimp [u,η]
        nlinarith [sq_nonneg ε]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (scaled_bound a m ha hA hb hL hu hu') (by linarith)
  obtain ⟨t,ht,htE⟩ := exists_tilt a m ha hA (mul_pos hu hL)
  have hmass := (H a m ha ht htE hM).trans (tilted_comparison a m ha hb hη.le ht htE (h.trans_le hle))
  have hprob := hr.2
  change (GaussianNorm.law m).real {x | r < b+Spectral.squared a x} ≤ exp (-L) at hprob
  have htail : (GaussianNorm.law m) {x | r < b+Spectral.squared a x} ≤ ENNReal.ofReal (exp (-L)) :=
    (ofReal_measureReal (by finiteness)).symm.le.trans (ENNReal.ofReal_le_ofReal hprob)
  apply hsm.not_ge
  apply hmass.trans
  calc
    _ ≤ ENNReal.ofReal (exp ((1+η)*(u*L))) * ENNReal.ofReal (exp (-L)) := mul_le_mul_right htail _
    _ = _ := by rw [← ENNReal.ofReal_mul (exp_nonneg _),← exp_add]; congr 2; dsimp [g]; ring

end
end ConfidenceBalls.TraceQuantile
