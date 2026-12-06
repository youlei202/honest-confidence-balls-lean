module

public import ConfidenceBalls.ContactWindowTest
public import ConfidenceBalls.ContactWindowScale

/-! Calibration against the testing exponent. Changing the confidence
exponent by one half of its logarithm absorbs the tangency prefactor.
The resulting test threshold is computed without the unknown bias. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

def windowLevel (x a : ℝ):=x-log x/2+a
def windowPosition (d : ℕ) (L : ℝ) (G : DiagnosticMatrix) (i j : Fin 2) (B : ℝ):=
  L*(1-testingExponent ((d:ℝ)/L) G i j B)-log L/2

theorem window_levels (L : ℕ→ℝ) (hL : Tendsto L atTop atTop) (a : ℝ) :
    Tendsto (fun n=>windowLevel (L n) a/L n) atTop (𝓝 1) ∧ Tendsto (fun n=>windowLevel (L n) a) atTop atTop := by
  have hh : Tendsto (fun n=>log (L n)/L n) atTop (𝓝 0):=Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hc : Tendsto (fun n=>a/L n) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hL
  have hr : Tendsto (fun n=>windowLevel (L n) a/L n) atTop (𝓝 1):=by
    have H:=(tendsto_const_nhds (x:=(1:ℝ))).sub (hh.div_const 2) |>.add hc
    simp only [zero_div,sub_zero,add_zero] at H
    apply H.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    dsimp only [windowLevel];field_simp [hn.ne']
  refine ⟨hr,?_⟩
  apply tendsto_atTop.mpr;intro x
  filter_upwards [hL.eventually_gt_atTop 0,hL.eventually_ge_atTop (2*x),hr.eventually (le_mem_nhds (by norm_num : (1/2:ℝ)<1))] with n hn hx h
  have hp:=(le_div_iff₀ hn).mp h
  linarith

theorem window_dim (d : ℕ→ℕ) (L : ℕ→ℝ) (hL : Tendsto L atTop atTop) {τ a : ℝ}
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) :
    Tendsto (fun n=>(d n:ℝ)/windowLevel (L n) a) atTop (𝓝 τ) := by
  have hh:=hv.div (window_levels L hL a).1 one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

theorem prefactor_budget {K α L ℓ : ℝ} (hK : 0<K) (hα : 0<α) (hL : 0<L) (hℓ : ℓ=windowLevel L (log (2*K/α)))
    (hr : L≤4*ℓ) : K/√ℓ*exp (-ℓ)≤α*exp (-L) := by
  have hpos : 0<ℓ:=by linarith only [hL,hr]
  have he : exp (-ℓ)=exp (-L)*√L*(2*K/α)⁻¹:=by
    rw [hℓ,windowLevel,show -(L-log L/2+log (2*K/α))= -L+(log L/2)-log (2*K/α) by ring,
      exp_sub,exp_add,exp_half,exp_log hL,exp_log (div_pos (mul_pos (by norm_num) hK) hα),div_eq_mul_inv]
  have hrt : √L≤2*√ℓ:=by
    have hh:=sqrt_le_sqrt hr
    rw [sqrt_mul (by norm_num : (0:ℝ)≤4)] at hh
    norm_num at hh
    exact hh
  rw [he]
  field_simp [hK.ne',hα.ne',(sqrt_pos.mpr hpos).ne']
  linarith only [hrt]

theorem past_window_threshold {v s L b : ℝ} (hv : 0<v) (hs : 0<s) (hL : 0<L) (hb : 0≤b)
    {G : DiagnosticMatrix} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j)
    (h : s≤testingExponent (s*v) G i j b) :
    (s*L)*squaredContact v G i j≤L*b := by
  have he : ¬b/s<squaredContact v G i j:=by
    intro low
    have ht:=(testing_lt_budget hv (div_nonneg hb hs.le) hs hG i j hij).mpr low
    rw [mul_div_cancel₀ _ hs.ne'] at ht
    exact h.not_gt ht
  have hu:=(le_div_iff₀ hs).mp (le_of_not_gt he)
  calc
    _=L*(squaredContact v G i j*s):=by ring
    _≤_:=mul_le_mul_of_nonneg_left hu hL.le

theorem minus_threshold (d : ℕ→ℕ) (L b : ℕ→ℝ) (hL : Tendsto L atTop atTop) {τ : ℝ} (hτ : 0<τ)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : DiagnosticMatrix} (hG : G.PosDef)
    (i j : Fin 2) (hij : i≠j) (hb : ∀n,0≤b n) (a : ℝ)
    (hz : Tendsto (fun n=>windowPosition (d n) (L n) G i j (b n)) atTop atBot) :
    ∀ᶠ n in atTop,windowLevel (L n) a*squaredContact ((d n:ℝ)/windowLevel (L n) a) G i j≤L n*b n := by
  let ℓ n:=windowLevel (L n) a
  filter_upwards [hL.eventually_gt_atTop 0,(window_levels L hL a).2.eventually_gt_atTop 0,
    (window_dim d L hL (a:=a) hv).eventually (lt_mem_nhds hτ),hz.eventually_le_atBot (-a)] with n hl he hd hn
  let s:=ℓ n/L n
  let v:=(d n:ℝ)/ℓ n
  have hs : 0<s:=div_pos he hl
  have hℓ : ℓ n≠0:=he.ne'
  have hp : s*v=(d n:ℝ)/L n:=by dsimp only [s,v];field_simp [hℓ,hl.ne']
  have hρ : s≤testingExponent (s*v) G i j (b n):=by
    rw [hp]
    apply (div_le_iff₀ hl).mpr
    change L n*(1-testingExponent ((d n:ℝ)/L n) G i j (b n))-log (L n)/2≤ -a at hn
    change L n-log (L n)/2+a≤_
    linarith only [hn]
  have hx:=past_window_threshold (L:=L n) hd hs hl (hb n) hG i j hij hρ
  simpa only [s,div_mul_cancel₀ _ hl.ne'] using hx

end
end ConfidenceBalls.Contact
