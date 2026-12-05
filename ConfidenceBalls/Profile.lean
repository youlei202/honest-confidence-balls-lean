module

public import ConfidenceBalls.OneSource
public import Mathlib.Analysis.Convex.Continuous

/-! Shape of the single-auxiliary variational profile. Bounds are on the
actual supremum over the entire cost fiber, including when a maximizing
Gram has not been selected. -/

@[expose] public section

namespace ConfidenceBalls.OneSource

open Real Set Filter
open scoped Topology

noncomputable section

def trusted (a : ℝ) : ℝ := Radial.upperRadius a 0 1

def attainable (a t : ℝ) : Set ℝ :=
  {u | ∃ S : Gram, PD S ∧ cost a S ≤ 1 ∧ diagnostic S = t ∧ value S = u}

def fiberValue (a t : ℝ) : ℝ := sSup (attainable a t)
def profile (a B : ℝ) : ℝ := fiberValue a (2*Radial.upperRadius a (B/2) 1)

theorem trusted_gt {a : ℝ} (ha : 0 < a) : a < trusted a := by
  simpa [trusted] using Radial.upper_gt_mean ha (k := 0) le_rfl zero_lt_one

theorem trusted_cost {a : ℝ} (ha : 0 < a) :
    (trusted a-a-a*log (trusted a/a))/2 = 1 := by
  rw [← Radial.central_rate ha (ha.trans (trusted_gt ha))]
  exact Radial.upper_rate ha le_rfl zero_lt_one

private theorem supporting_tilt {a : ℝ} (ha : 0 < a) :
    ∃ h, 0 < h ∧ h < 1/2 ∧ Radial.tilt a 0 (trusted a) h = 1 := by
  let v := Radial.upperParam a 0 1
  obtain ⟨hv,he⟩ := Radial.upper_spec ha (k := 0) le_rfl zero_lt_one
  change 1 < v at hv
  change Radial.energy a 0 v = _ at he
  have hv0 : 0 < v := by linarith
  refine ⟨_, ?_, Radial.optimalTilt_lt hv0, ?_⟩
  · unfold Radial.optimalTilt
    linarith [(inv_lt_one₀ hv0).mpr hv]
  · change Radial.tilt a 0 (Radial.radiusAt a 0 v) _ = _
    rw [Radial.tilt_at_root hv0, he]
    norm_num

/-- An explicit penalty for nonzero correlation, even arbitrarily close
to the trusted upper tail. -/
theorem cost_penalty {a : ℝ} (ha : 0 < a) {S : Gram} (hS : PD S) :
    Radial.rate a 0 S.x + a/2 * (S.z^2/(S.x*S.y)) ≤ cost a S := by
  have hx := x_pos hS
  have hr := hS.2
  have hlog := log_le_sub_one_of_pos (div_pos hr hx)
  have he : residual S/S.x - 1 = -(S.z^2/(S.x*S.y)) := by
    unfold residual
    field_simp [hx.ne', hS.1.ne']
    ring
  rw [he, log_div hr.ne' hx.ne'] at hlog
  rw [Radial.central_rate ha hx, cost, log_div hx.ne' ha.ne', log_div hr.ne' ha.ne']
  linarith only [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ a/2), oneSide_nonneg ha hS.1]

theorem trusted_bounds {a : ℝ} (ha : 0 < a) {S : Gram} (hS : PD S) (hc : cost a S ≤ 1) :
    S.x ≤ trusted a ∧ a*S.z^2 ≤ (trusted a-S.x)*(S.x*S.y) := by
  obtain ⟨h,hh,hh',he⟩ := supporting_tilt ha
  have hx := x_pos hS
  have hy := hS.1
  have hl := Radial.tilt_le_rate ha (k := 0) le_rfl hx hh'
  have hb := cost_penalty ha hS
  simp only [Radial.tilt, zero_mul, zero_div, sub_zero] at hl he
  have hp : a/2*(S.z^2/(S.x*S.y)) ≤ h*(trusted a-S.x) := by linarith only [hl,he,hb,hc]
  have hq : S.x ≤ trusted a := by
    by_contra! hbad
    have := mul_neg_of_pos_of_neg hh (sub_neg.mpr hbad)
    have : 0 ≤ a/2*(S.z^2/(S.x*S.y)) := by positivity
    linarith
  refine ⟨hq, ?_⟩
  have hlt := mul_le_mul_of_nonneg_right hh'.le (sub_nonneg.mpr hq)
  have hdiv : a*S.z^2/(S.x*S.y) ≤ trusted a-S.x := calc
    _ = 2*(a/2*(S.z^2/(S.x*S.y))) := by ring
    _ ≤ 2*((1/2)*(trusted a-S.x)) := mul_le_mul_of_nonneg_left (hp.trans hlt) (by norm_num)
    _ = _ := by ring
  exact (div_le_iff₀ (mul_pos hx hy)).mp hdiv

private theorem diag_mem {a x t : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hy : a ≤ t-x) (hc : (x-a-a*log (x/a))/2 ≤ 1) :
    x-x^2/t ∈ attainable a t := by
  have hy' := ha.trans_le hy
  let S : Gram := ⟨x,0,t-x⟩
  have hS : PD S := ⟨hy',by simpa [S,residual] using hx⟩
  have ht : diagnostic S = t := by dsimp [S,diagnostic]; ring
  refine ⟨S,hS,?_,ht,?_⟩
  · simpa [S,cost,oneSide,not_lt.mpr hy,residual,sub_div,mul_div_assoc,div_mul_eq_mul_div] using hc
  · rw [value,ht]
    simp [S]

theorem attainable_nonempty {a t : ℝ} (ha : 0 < a) (ht : 2*a ≤ t) : (attainable a t).Nonempty :=
  ⟨_,diag_mem ha ha (by linarith) (by simp [ha.ne'])⟩

theorem attainable_bdd {a : ℝ} (ha : 0 < a) (t : ℝ) : BddAbove (attainable a t) := by
  refine ⟨trusted a, ?_⟩
  rintro _ ⟨S,hS,hc,_,rfl⟩
  exact (value_le_x hS).trans (trusted_bounds ha hS hc).1

private theorem uniform_gap {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∃ e > 0, ∀ u ∈ attainable a t, u ≤ trusted a-e := by
  let q := trusted a
  let c := 2*q*(q+t)/a
  have hq : 0 < q := ha.trans (trusted_gt ha)
  have hc : 0 < c := by dsimp [c]; positivity
  let d := 2*(q+2*(t+c))
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨q^2/d, by positivity, ?_⟩
  rintro _ ⟨S,hS,hcost,hdiag,rfl⟩
  obtain ⟨hxq,hcor⟩ := trusted_bounds ha hS hcost
  change S.x ≤ q at hxq
  change a*S.z^2 ≤ (q-S.x)*(S.x*S.y) at hcor
  have hx := x_pos hS
  have hy := hS.1
  have hdet := hS.2
  unfold residual at hdet
  have hyt : S.y ≤ 2*(q+t) := by
    have hs : 0 ≤ (S.y-2*S.z)^2/S.y := by positivity
    have he : 2*(S.x+diagnostic S)-S.y = (S.y-2*S.z)^2/S.y+4*residual S := by
      unfold diagnostic residual
      field_simp [hy.ne']
      ring
    rw [hdiag] at he
    linarith [hS.2]
  let e := q-value S
  have heq : e = q-S.x+(S.x-S.z)^2/t := by dsimp [e,value]; rw [hdiag]; ring
  have hxe : q-S.x ≤ e := by rw [heq]; exact le_add_of_nonneg_right (by positivity)
  have hqe : 0 ≤ e := (sub_nonneg.mpr hxq).trans hxe
  have hxy : S.x*S.y ≤ q*(2*(q+t)) := mul_le_mul hxq hyt hy.le hq.le
  have hze : S.z^2 ≤ c*e := by
    have hbound := mul_le_mul (a := q-S.x) (b := e) (c := S.x*S.y) (d := q*(2*(q+t)))
      hxe hxy (mul_nonneg hx.le hy.le) hqe
    calc
      S.z^2 ≤ e*(q*(2*(q+t)))/a := (le_div_iff₀ ha).mpr (by linarith only [hcor,hbound])
      _ = c*e := by dsimp [c]; ring
  have hxze : (S.x-S.z)^2 ≤ t*e := by
    have he' : (S.x-S.z)^2/t ≤ e := by linarith [sub_nonneg.mpr hxq]
    have := (div_le_iff₀ ht).mp he'
    linarith
  have hs₁ : S.x^2 ≤ 2*(t+c)*e := by nlinarith only [sq_nonneg (S.x-2*S.z), hze, hxze]
  have hs₂ : (q-S.x)^2 ≤ q*e := by
    have h := mul_le_mul (a := q-S.x) (b := q) (c := q-S.x) (d := e)
      (by linarith) hxe (sub_nonneg.mpr hxq) hq.le
    linarith only [h]
  have hfinal : q^2 ≤ e*d := by
    dsimp [d]
    nlinarith only [sq_nonneg (q-2*S.x),hs₁,hs₂]
  have hdiv := (div_le_iff₀ hd).mpr hfinal
  change value S ≤ q-q^2/d
  linarith only [hdiv, (show e = q-value S from rfl)]

theorem fiber_lt_trusted {a t : ℝ} (ha : 0 < a) (ht : 2*a ≤ t) : fiberValue a t < trusted a := by
  obtain ⟨e,he,hb⟩ := uniform_gap ha (show 0 < t by linarith)
  exact (csSup_le (attainable_nonempty ha ht) hb).trans_lt (sub_lt_self _ he)

theorem large_bias_bracket {a t : ℝ} (ha : 0 < a) (ht : trusted a+a ≤ t) :
    trusted a-(trusted a)^2/t ≤ fiberValue a t ∧ fiberValue a t < trusted a := by
  have hq := trusted_gt ha
  exact ⟨le_csSup (attainable_bdd ha t) (diag_mem ha (ha.trans hq) (by linarith) (trusted_cost ha).le),
    fiber_lt_trusted ha (by linarith)⟩

theorem tendsto_fiber {a : ℝ} (ha : 0 < a) : Tendsto (fiberValue a) atTop (𝓝 (trusted a)) := by
  have hd := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul ((trusted a)^2)
  have hl : Tendsto (fun t : ℝ => trusted a-(trusted a)^2/t) atTop (𝓝 (trusted a)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := trusted a)).sub hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (trusted a+a)] with t ht using (large_bias_bracket ha ht).1
  · filter_upwards [eventually_ge_atTop (trusted a+a)] with t ht using (large_bias_bracket ha ht).2.le

theorem fiber_concave {a : ℝ} (ha : 0 < a) : ConcaveOn ℝ (Ici (2*a)) (fiberValue a) := by
  refine ⟨convex_Ici _, ?_⟩
  intro t ht s hs p q hp hq hpq
  simp only [smul_eq_mul]
  let r := fiberValue a (p*t+q*s)
  have both : ∀ u ∈ attainable a t, ∀ z ∈ attainable a s, p*u+q*z ≤ r := by
    rintro _ ⟨S,hS,cS,dS,rfl⟩ _ ⟨T,hT,cT,dT,rfl⟩
    apply (value_mix hS hT hp hq hpq).trans (le_csSup (attainable_bdd ha _) ?_)
    refine ⟨mix p q S T,mix_pd hS hT hp hq hpq,(cost_mix ha hS hT hp hq hpq).trans ?_, ?_,rfl⟩
    · calc
        _ ≤ p*1+q*1 := add_le_add (mul_le_mul_of_nonneg_left cS hp) (mul_le_mul_of_nonneg_left cT hq)
        _ = _ := by linarith
    · rw [diag_mix,dS,dT]
  have ht' := csSup_mem_closure (attainable_nonempty ha ht) (attainable_bdd ha t)
  have hs' := csSup_mem_closure (attainable_nonempty ha hs) (attainable_bdd ha s)
  have pass : ∀ u ∈ attainable a t, p*u+q*fiberValue a s ≤ r := by
    intro u hu
    exact closure_minimal (t := {z : ℝ | p*u+q*z ≤ r}) (both u hu)
      (isClosed_le (by fun_prop) continuous_const) hs'
  exact closure_minimal (t := {u : ℝ | p*u+q*fiberValue a s ≤ r}) pass
    (isClosed_le (by fun_prop) continuous_const) ht'

theorem fiber_strictMono {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fiberValue a) (Ici (2*a)) := by
  intro x hx y hy hxy
  have hyq := fiber_lt_trusted ha hy
  have hev := (tendsto_fiber ha).eventually (lt_mem_nhds hyq)
  obtain ⟨z,hz,hz'⟩ := (hev.and (eventually_gt_atTop y)).exists
  have hzmem : z ∈ Ici (2*a) := hy.trans hz'.le
  exact (fiber_concave ha).strictMonoOn hzmem hz' hz
    (show x ∈ Ici (2*a) ∩ Iic y from ⟨hx,hxy.le⟩) ⟨hy,le_rfl⟩ hxy

/-- A single explicit feasible Gram beats half the trusted benchmark at zero bias. -/
theorem zero_bias_gap {a : ℝ} (ha : 0 < a) : trusted a/2 < profile a 0 := by
  let q := trusted a
  have hq : a < q := trusted_gt ha
  have hq0 : 0 < q := by linarith
  let x := (q+a)/2
  let z := (q-a)/2
  let y := x + 2*(q-a)
  let S : Gram := ⟨x,z,y⟩
  have hx : 0 < x := by dsimp [x]; linarith
  have hyx : x ≤ y := by dsimp [y]; linarith
  have hy : 0 < y := hx.trans_le hyx
  have hya : a ≤ y := by dsimp [y,x]; linarith
  have hres : a*q/x ≤ residual S := by
    have h₁ := div_le_div_of_nonneg_left (sq_nonneg z) hx hyx
    have h₂ : x-z^2/x = a*q/x := by
      field_simp [hx.ne']
      dsimp [x,z]
      ring
    change a*q/x ≤ x-z^2/y
    linarith
  have hr := (div_pos (mul_pos ha hq0) hx).trans_le hres
  have hS : PD S := ⟨hy,hr⟩
  have ht : diagnostic S = 2*q := by dsimp [diagnostic,S,y,x,z]; ring
  have hc : cost a S ≤ 1 := by
    have h₁ : q/x ≤ residual S/a := (le_div_iff₀ ha).mpr (by convert hres using 1; ring)
    have h₂ := log_le_log (div_pos hq0 hx) h₁
    have h₃ := log_le_sub_one_of_pos (div_pos hx ha)
    have h₄ := trusted_cost ha
    change (q-a-a*log (q/a))/2 = 1 at h₄
    rw [log_div hq0.ne' hx.ne'] at h₂
    rw [log_div hx.ne' ha.ne'] at h₃
    rw [log_div hq0.ne' ha.ne'] at h₄
    have h₅ : a*(log x-log a) ≤ x-a := by
      calc
        _ ≤ a*(x/a-1) := mul_le_mul_of_nonneg_left h₃ ha.le
        _ = _ := by field_simp
    have h₆ : q+a = 2*x := by dsimp [x]; ring
    change (x-a)/2-a/2*log (residual S/a)+oneSide a y ≤ 1
    rw [oneSide, ite_eq_right (not_lt.mpr hya)]
    linarith only [h₄, h₅, h₆, mul_le_mul_of_nonneg_left h₂ ha.le]
  have hval : q/2 < value S := by
    have h₁ : a^2/(2*q) < a/2 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith [mul_pos ha (sub_pos.mpr hq)])
    rw [value,ht]
    change q/2 < x-(x-z)^2/(2*q)
    have h₂ : x-z=a := by dsimp [x,z]; ring
    rw [h₂]
    dsimp [x]
    linarith
  change q/2 < fiberValue a (2*Radial.upperRadius a (0/2) 1)
  rw [zero_div]
  exact hval.trans_le (le_csSup (attainable_bdd ha (2*q)) ⟨S,hS,hc,ht,rfl⟩)

theorem profile_strictMono {a : ℝ} (ha : 0 < a) : StrictMonoOn (profile a) (Ici 0) := by
  intro B hB B' hB' hlt
  have hb : 0 ≤ B/2 := div_nonneg hB (by norm_num)
  have hb' : 0 ≤ B'/2 := div_nonneg hB' (by norm_num)
  have h₁ := Radial.upper_gt_mean ha hb zero_lt_one
  have h₂ := Radial.upper_gt_mean ha hb' zero_lt_one
  apply fiber_strictMono ha (show 2*a ≤ _ by linarith) (show 2*a ≤ _ by linarith)
  have h := Radial.upper_strictMono_bias ha (u := 1) zero_lt_one hb hb' (by linarith : B/2 < B'/2)
  linarith

theorem profile_continuous {a : ℝ} (ha : 0 < a) : ContinuousOn (profile a) (Ici 0) := by
  have hf : ContinuousOn (fiberValue a) (Ioi (2*a)) := by
    simpa using (fiber_concave ha).continuousOn_interior
  have hdiv : ContinuousOn (fun B : ℝ => B/2) (Ici 0) := by fun_prop
  have hr : ContinuousOn (fun B => Radial.upperRadius a (B/2) 1) (Ici 0) :=
    (Radial.upper_continuous ha zero_lt_one).comp hdiv (fun _ hB => div_nonneg hB (by norm_num))
  apply hf.comp (ContinuousOn.const_mul hr 2)
  intro B hB
  have hb : 0 ≤ B/2 := div_nonneg hB (by norm_num)
  change 2*a < 2*Radial.upperRadius a (B/2) 1
  linarith [Radial.upper_gt_mean ha hb zero_lt_one]

theorem profile_limit {a : ℝ} (ha : 0 < a) : Tendsto (profile a) atTop (𝓝 (trusted a)) := by
  apply (tendsto_fiber ha).comp
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (max 0 b)] with B hB
  have hB0 : 0 ≤ B := (le_max_left 0 b).trans hB
  have hb : b ≤ B := (le_max_right 0 b).trans hB
  have h := Radial.upper_gt_mean ha (k := B/2) (by positivity) zero_lt_one
  change b ≤ 2*Radial.upperRadius a (B/2) 1
  linarith

end
end ConfidenceBalls.OneSource
