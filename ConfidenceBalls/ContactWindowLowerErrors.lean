module

public import ConfidenceBalls.ContactWindowLowerConcentration

/-! Division by the probability of the contact box loses a factor of order
the square root of the confidence exponent. Both the sharp and the strict
change-of-measure bounds remain vanishing after this normalization. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

theorem box_inverse_bound {m : ℝ≥0∞} {x : ℝ} (hx : 0<x) (hm : x⁻¹≤m.toReal) :
    m⁻¹≤ENNReal.ofReal x := by
  have hh:=(ENNReal.ofReal_le_ofReal hm).trans ENNReal.ofReal_toReal_le
  rw [ENNReal.ofReal_inv_of_pos hx] at hh
  simpa only [inv_inv] using (ENNReal.inv_le_inv.mpr hh)

private theorem normalized_small {L u : ℕ→ℝ} {M I : ℕ→ℝ≥0∞} {C : ℝ} (hC : 0<C) (hL : Tendsto L atTop atTop)
    (hM : ∀ᶠ n in atTop,(C*√(L n))⁻¹≤(M n).toReal)
    (hI : ∀ᶠ n in atTop,I n≤ENNReal.ofReal (u n))
    (hu : Tendsto (fun n=>√(L n)*u n) atTop (𝓝 0)) :
    Tendsto (fun n=>(M n)⁻¹*I n) atTop (𝓝 0) := by
  have h0:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hu.const_mul C)
  simp only [mul_zero,ENNReal.ofReal_zero,Function.comp_def] at h0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (Eventually.of_forall fun _=>bot_le) 
  filter_upwards [hL.eventually_gt_atTop 0,hM,hI] with n hl hm hi
  rw [←mul_assoc,ENNReal.ofReal_mul (mul_nonneg hC.le (sqrt_nonneg _))]
  exact mul_le_mul' (box_inverse_bound (mul_pos hC (sqrt_pos.mpr hl)) hm) hi

theorem normalized_contact_errors {L r : ℕ→ℝ} {M I : ℕ→ℝ≥0∞} {C a k : ℝ} (hC : 0<C) (hL : Tendsto L atTop atTop)
    (hz : Tendsto (fun n=>L n*(1-r n)-log (L n)/2) atTop atTop)
    (hM : ∀ᶠ n in atTop,(C*√(L n))⁻¹≤(M n).toReal)
    (hI : ∀ᶠ n in atTop,I n≤SingleLower.ee (L n*r n+a)*SingleLower.ee (k-L n)) :
    Tendsto (fun n=>(M n)⁻¹*I n) atTop (𝓝 0) := by
  apply normalized_small hC hL hM (u:= fun n=>exp (L n*r n+(a+k))*exp (-(L n)))
  · filter_upwards [hI] with n hn
    rw [←SingleLower.ee_add] at hn
    rw [←exp_add]
    convert hn using 3;unfold SingleLower.ee;congr 2;ring
  · exact box_budget_tendsto (a:=a+k) hL hz |>.congr fun n=>mul_assoc ..

theorem normalized_strict_errors (d : ℕ→ℕ) {L : ℕ→ℝ} {M I : ℕ→ℝ≥0∞} {C a k J v : ℝ}
    (hC : 0<C) (hJ : 0≤J) (ha : a<1) (hv : 0<v) (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 v))
    (hM : ∀ᶠ n in atTop,(C*√(L n))⁻¹≤(M n).toReal)
    (hI : ∀ᶠ n in atTop,I n≤SingleLower.ee (k-(1-a)*L n)+ENNReal.ofReal (J/(d n:ℝ))) :
    Tendsto (fun n=>(M n)⁻¹*I n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n=>L n*(1-a)-log (L n)/2) atTop atTop := by
    have hh : Tendsto (fun n=>log (L n)/L n) atTop (𝓝 0):=Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
    have hp : Tendsto (fun n=>(1-a)-log (L n)/L n/2) atTop (𝓝 (1-a)):=by
      simpa only [zero_div,sub_zero] using (tendsto_const_nhds (x:=1-a)).sub (hh.div_const 2)
    apply tendsto_atTop.mpr;intro z
    have hpos : 0<(1-a)/2:=by linarith
    filter_upwards [hp.eventually (le_mem_nhds (by linarith : (1-a)/2<1-a)),
      hL.eventually_ge_atTop (z/((1-a)/2)),hL.eventually_gt_atTop 0] with n hn hz h0
    have hh' := mul_le_mul_of_nonneg_left hn h0.le
    have hz' := (div_le_iff₀ hpos).mp hz
    field_simp [h0.ne'] at hh'
    nlinarith only [hz',hh',h0]
  have hx : Tendsto (fun n=>√(L n)*exp (k-(1-a)*L n)) atTop (𝓝 0) := by
    apply (box_budget_tendsto (a:=k) hL hs).congr
    intro n;rw [mul_assoc,←exp_add];congr 2;ring
  have hy : Tendsto (fun n=>√(L n)*(J/(d n:ℝ))) atTop (𝓝 0) := by
    have hh:=((tendsto_const_nhds (x:=J)).div hd hv.ne').div_atTop (tendsto_sqrt_atTop.comp hL)
    apply hh.congr'
    filter_upwards [hd.eventually (lt_mem_nhds hv),hL.eventually_gt_atTop 0] with n hn hl
    have hd0 : (d n:ℝ)≠0:=by intro he;rw [he,zero_div] at hn;exact lt_irrefl _ hn
    change J/((d n:ℝ)/L n)/√(L n)=√(L n)*(J/(d n:ℝ))
    field_simp [hd0,hl.ne',(sqrt_pos.mpr hl).ne']
    linear_combination -J*(sq_sqrt hl.le)
  have hsum : Tendsto (fun n=>√(L n)*(exp (k-(1-a)*L n)+J/(d n:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_add,add_zero] using hx.add hy
  apply normalized_small hC hL hM _ hsum
  filter_upwards [hI] with n hn
  rwa [ENNReal.ofReal_add (exp_nonneg _) (div_nonneg hJ (by positivity))]

end
end ConfidenceBalls.Contact
