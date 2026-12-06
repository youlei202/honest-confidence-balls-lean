module

public import ConfidenceBalls.TraceQuantileBenchmark
public import ConfidenceBalls.TraceGainMoment

/-! Quantiles of a covariance sum, including singular summands.
Both triangle inequalities use the same pair of Gaussian observations. -/

@[expose] public section

namespace ConfidenceBalls.TraceQuantile

open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped ENNReal NNReal Topology Matrix RealInnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def scale (C : Matrix ι ι ℝ) (L : ℝ) := C.trace+L*‖TraceGaussian.mat C‖
def perturbRadius (C : Matrix ι ι ℝ) (L : ℝ) := √(3*scale C L)

theorem scale_nonneg {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {L : ℝ} (hL : 0≤L) :
    0≤scale C L := add_nonneg hC.trace_nonneg (mul_nonneg hL (norm_nonneg _))

private theorem normQuantile_le (m : Vec ι) (C : Matrix ι ι ℝ) {r L : ℝ} (hr : 0≤r)
    (ht : (multivariateGaussian m C).real {y | r < ‖y‖} ≤ exp (-L)) :
    normQuantile m C L ≤ r := by
  unfold normQuantile
  apply csInf_le
  · exact ⟨0,fun _ h => h.1⟩
  · exact ⟨hr,ht⟩

theorem perturb_tail {D : Matrix ι ι ℝ} (hD : D.PosSemidef) {L : ℝ} (hL : 0<L) :
    (multivariateGaussian 0 D).real {y | perturbRadius D L < ‖y‖} ≤ exp (-L) := by
  let T := D.trace
  let d := ‖TraceGaussian.mat D‖
  have hT : 0≤T := hD.trace_nonneg
  have hdl : 0≤d*L := mul_nonneg (norm_nonneg _) hL.le
  have hs : 2*√(d*T*L) ≤ T+d*L := by
    rw [show d*T*L=T*(d*L) by ring,sqrt_mul hT]
    nlinarith only [sq_nonneg (√T-√(d*L)),sq_sqrt hT,sq_sqrt hdl]
  have htail := (TraceGaussian.tails_trace hD (0:Vec ι) hL).1
  simp only [norm_zero,zero_pow (by decide : 2≠0),add_zero,mul_zero] at htail
  apply le_trans _ htail
  refine measureReal_mono ?_ (by finiteness)
  intro x hx
  change √(3*scale D L) < ‖x‖ at hx
  have hx' := ((sq_lt_sq₀ (sqrt_nonneg _) (norm_nonneg x)).mpr hx)
  rw [sq_sqrt (mul_nonneg (by norm_num) (scale_nonneg hD hL.le))] at hx'
  change T+2*√(d*T*L)+2*d*L < ‖x‖^2
  change 3*(T+L*d)<‖x‖^2 at hx'
  nlinarith

theorem center_norm_nonneg {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {L : ℝ} (hL : 0<L) :
    0≤normQuantile 0 C L := by
  unfold normQuantile
  apply le_csInf
  · exact ⟨perturbRadius C L,sqrt_nonneg _,perturb_tail hC hL⟩
  · intro _ h
    exact h.1

theorem center_norm_tail {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {L : ℝ} (hL : 0<L) :
    (multivariateGaussian 0 C).real {y | normQuantile 0 C L < ‖y‖} ≤ exp (-L) := by
  by_cases hn : C=0
  · subst C
    have hr : perturbRadius (0:Matrix ι ι ℝ) L=0 := by
      have hm : TraceGaussian.mat (0:Matrix ι ι ℝ)=0 := by ext x i; simp [TraceGaussian.mat_apply]
      simp [perturbRadius,scale,hm]
    have hzero := normQuantile_le (0:Vec ι) (0:Matrix ι ι ℝ) (sqrt_nonneg _) (perturb_tail hC hL)
    change normQuantile 0 (0:Matrix ι ι ℝ) L ≤ perturbRadius 0 L at hzero
    rw [hr] at hzero
    rw [le_antisymm hzero (center_norm_nonneg hC hL),← hr]
    exact perturb_tail hC hL
  · rw [normQuantile_eq_sqrt _ hC hn hL]
    have h := squareQuantile_tail (0:Vec ι) hC hn hL
    have he : {y : Vec ι | √(squareQuantile 0 C L) < ‖y‖} = {y | squareQuantile 0 C L < ‖y‖^2} := by
      ext y
      change √(squareQuantile 0 C L) < ‖y‖ ↔ squareQuantile 0 C L < ‖y‖^2
      rw [← sq_lt_sq₀ (sqrt_nonneg _) (norm_nonneg y),sq_sqrt (squareQuantile_nonneg _ hC hn hL)]
    rwa [he]

theorem center_add_law {C D : Matrix ι ι ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    ((multivariateGaussian 0 C).prod (multivariateGaussian 0 D)).map (fun p => p.1+p.2) =
      multivariateGaussian 0 (C+D) := by
  simpa only [add_zero] using (TraceGain.independent_sum (0:Vec ι) 0 hC hD).map_eq

omit [DecidableEq ι] in
private theorem outer_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F G H : Ω → Vec ι} (h : ∀ z, ‖F z‖≤‖G z‖+‖H z‖) {r s : ℝ} :
    μ.real {z | r+s<‖F z‖} ≤ μ.real {z | r<‖G z‖}+μ.real {z | s<‖H z‖} := by
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (by finiteness)
  intro z hz
  change r+s < ‖F z‖ at hz
  by_cases hg : r<‖G z‖
  · exact Or.inl hg
  · exact Or.inr (show s<‖H z‖ by linarith [h z])

/-- Adding an independent Gaussian perturbs both directions of the
quantile comparison, at a confidence-exponent change of log two. -/
theorem add_comparison {C D : Matrix ι ι ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef) {L : ℝ} (hL : 0<L) :
    let l := L+log 2
    normQuantile 0 (C+D) L ≤ normQuantile 0 C l+perturbRadius D l ∧
    normQuantile 0 C L ≤ normQuantile 0 (C+D) l+perturbRadius D l := by
  let l := L+log 2
  let μ := (multivariateGaussian 0 C).prod (multivariateGaussian 0 D)
  let F (z : Vec ι × Vec ι) := z.1+z.2
  have hF : Measurable F := by dsimp [F];fun_prop
  have hl : 0<l := add_pos_of_pos_of_nonneg hL (log_nonneg (by norm_num))
  have hs (r : ℝ) : μ.real {z | r < ‖F z‖} = (multivariateGaussian 0 (C+D)).real {z | r < ‖z‖} := by
    rw [← center_add_law hC hD,map_measureReal_apply hF (measurableSet_lt measurable_const (by fun_prop))]
    rfl
  have hfst (r : ℝ) : μ.real {z | r < ‖z.1‖} = (multivariateGaussian 0 C).real {z | r < ‖z‖} := by
    simpa only [μ,Set.preimage_ofPred_eq,map_measureReal_apply measurable_fst (measurableSet_lt measurable_const (by fun_prop : Measurable (norm : Vec ι → ℝ)))] using
      congrArg (fun M : Measure (Vec ι) => M.real {z | r<‖z‖}) (measurePreserving_fst (μ := multivariateGaussian 0 C) (ν := multivariateGaussian 0 D)).map_eq
  have hsnd (r : ℝ) : μ.real {z | r < ‖z.2‖} = (multivariateGaussian 0 D).real {z | r < ‖z‖} := by
    simpa only [μ,Set.preimage_ofPred_eq,map_measureReal_apply measurable_snd (measurableSet_lt measurable_const (by fun_prop : Measurable (norm : Vec ι → ℝ)))] using
      congrArg (fun M : Measure (Vec ι) => M.real {z | r<‖z‖}) (measurePreserving_snd (μ := multivariateGaussian 0 C) (ν := multivariateGaussian 0 D)).map_eq
  have hprob : exp (-l)+exp (-l)=exp (-L) := by
    dsimp [l]
    rw [neg_add,exp_add,exp_neg (log 2),exp_log (by norm_num : (0:ℝ)<2)]
    ring
  have hback (z : Vec ι × Vec ι) : ‖z.1‖ ≤ ‖F z‖+‖z.2‖ := by
    simpa [F] using norm_sub_le (z.1+z.2) z.2
  constructor
  · apply normQuantile_le _ _ (add_nonneg (center_norm_nonneg hC hl) (sqrt_nonneg _))
    rw [← hs]
    apply (outer_union μ (F := F) (G := Prod.fst) (H := Prod.snd) (fun z => norm_add_le z.1 z.2)).trans
    rw [hfst,hsnd,← hprob]
    exact add_le_add (center_norm_tail hC hl) (perturb_tail hD hl)
  · apply normQuantile_le _ _ (add_nonneg (center_norm_nonneg (hC.add hD) hl) (sqrt_nonneg _))
    rw [← hfst]
    apply (outer_union μ (F := Prod.fst) (G := F) (H := Prod.snd) hback).trans
    rw [hs,hsnd,← hprob]
    exact add_le_add (center_norm_tail (hC.add hD) hl) (perturb_tail hD hl)

private theorem perturb_ratio {C D : Matrix ι ι ℝ} (hC : C.PosSemidef) (hn : C≠0)
    (hD : D.PosSemidef) {L j : ℝ} (hL : 0<L) (hj : 0≤j) (hj' : j≤2*L)
    (hlower : scale C L/4 ≤ (normQuantile 0 C L)^2) :
    perturbRadius D j / normQuantile 0 C L ≤ √(24*(scale D L/scale C L)) := by
  let q := normQuantile 0 C L
  let r := scale D L/scale C L
  have hc : 0<scale C L := add_pos_of_pos_of_nonneg (positive_trace hC hn) (mul_nonneg hL.le (norm_nonneg _))
  have hq : 0<q := by
    have := center_norm_nonneg hC hL
    change 0≤q at this
    change scale C L / 4 ≤ q^2 at hlower
    nlinarith
  have hr : 0≤r := div_nonneg (scale_nonneg hD hL.le) hc.le
  have hid : r*scale C L=scale D L := div_mul_cancel₀ _ hc.ne'
  have hjD : scale D j≤2*scale D L := by
    unfold scale
    nlinarith only [mul_le_mul_of_nonneg_right hj' (norm_nonneg (TraceGaussian.mat D)),hD.trace_nonneg]
  change perturbRadius D j/q≤√(24*r)
  rw [div_le_iff₀ hq]
  apply (sq_le_sq₀ (sqrt_nonneg _) (mul_nonneg (sqrt_nonneg _) hq.le)).mp
  change (√(3*scale D j))^2≤(√(24*r)*q)^2
  rw [sq_sqrt (mul_nonneg (by norm_num) (scale_nonneg hD hj)),mul_pow,sq_sqrt (by positivity)]
  have hcal := mul_le_mul_of_nonneg_left hlower hr
  change r*(scale C L/4)≤r*q^2 at hcal
  nlinarith only [hcal,hid,hjD]

/-- Covariance deletion of negligible trace and confidence-adjusted operator
norm preserves the true centered Gaussian quantile, even at a perturbed
confidence exponent. Neither summand needs to be invertible. -/
theorem deletion_stability (I : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    (C D : (n : ℕ) → Matrix (I n) (I n) ℝ) (hC : ∀ n, (C n).PosSemidef)
    (hD : ∀ n, (D n).PosSemidef) (hn : ∀ n, C n+D n ≠ 0)
    (L L' : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hr : Tendsto (fun n => L' n/L n) atTop (𝓝 1))
    (hloss : Tendsto (fun n => scale (D n) (L n)/scale (C n+D n) (L n)) atTop (𝓝 0)) :
    Tendsto (fun n => normQuantile 0 (C n) (L' n)/normQuantile 0 (C n+D n) (L n))
      atTop (𝓝 1) := by
  let S n := C n+D n
  let p n := L' n+log 2
  let m n := L' n-log 2
  let q n := normQuantile 0 (S n) (L n)
  let e n := √(24*(scale (D n) (L n)/scale (S n) (L n)))
  have hs n : (S n).PosSemidef := (hC n).add (hD n)
  have hz : Tendsto (fun n => log 2 / L n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
  have hp : Tendsto (fun n => p n/L n) atTop (𝓝 1) := by
    simpa only [p,add_div,add_zero] using hr.add hz
  have hm : Tendsto (fun n => m n/L n) atTop (𝓝 1) := by
    simpa only [m,sub_div,sub_zero] using hr.sub hz
  have hlow := matrix_level_stability I (fun _ => 0) S hs hn L m hL hm
  have hhigh := matrix_level_stability I (fun _ => 0) S hs hn L p hL hp
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e,S,Function.comp_def,mul_zero,sqrt_zero] using (continuous_sqrt.tendsto (24*0)).comp (hloss.const_mul 24)
  have hbounds : ∀ᶠ n in atTop,
      normQuantile 0 (S n) (m n)/q n - e n ≤ normQuantile 0 (C n) (L' n)/q n ∧
      normQuantile 0 (C n) (L' n)/q n ≤ normQuantile 0 (S n) (p n)/q n + e n := by
    obtain ⟨K,hK,H⟩ := centered_benchmark
    filter_upwards [hL.eventually_ge_atTop K,hm.eventually_const_lt (by norm_num : (0:ℝ)<1),
      hp.eventually_lt_const (by norm_num : (1:ℝ)<2)] with n hLn hmn hpn
    have hl := hK.trans_le hLn
    have hm' : 0 < m n := by simpa only [lt_div_iff₀ hl,zero_mul] using hmn
    have hp' : p n≤2*L n := ((div_lt_iff₀ hl).mp hpn).le
    have hlog : 0≤log 2 := log_nonneg (by norm_num)
    have hLp : 0<L' n := by dsimp [m] at hm'; linarith
    have hL'p : L' n ≤ p n := by dsimp [p]; linarith
    have hcal := (H (hs n) (hn n) hLn).1
    have hq : 0 < q n := by
      have hh := center_norm_nonneg (hs n) hl
      have hc := positive_trace (hs n) (hn n)
      change 0 ≤ q n at hh
      change ((S n).trace+L n*‖TraceGaussian.mat (S n)‖)/4 ≤ (q n)^2 at hcal
      nlinarith [mul_nonneg hl.le (norm_nonneg (TraceGaussian.mat (S n)))]
    have he₁ := perturb_ratio (hs n) (hn n) (hD n) hl hLp.le (hL'p.trans hp') hcal
    have he₂ := perturb_ratio (hs n) (hn n) (hD n) hl (hLp.le.trans hL'p) hp' hcal
    have ho := (add_comparison (hC n) (hD n) hm').1
    have hu := (add_comparison (hC n) (hD n) hLp).2
    rw [show m n+log 2=L' n by dsimp [m]; ring] at ho
    have hlo := div_le_div_of_nonneg_right ho hq.le
    have hup := div_le_div_of_nonneg_right hu hq.le
    rw [add_div] at hlo hup
    change normQuantile 0 (S n) (m n)/q n ≤ normQuantile 0 (C n) (L' n)/q n+perturbRadius (D n) (L' n)/q n at hlo
    change normQuantile 0 (C n) (L' n)/q n ≤ normQuantile 0 (S n) (p n)/q n+perturbRadius (D n) (p n)/q n at hup
    constructor
    · exact sub_le_iff_le_add.mpr (hlo.trans (add_le_add_right he₁ _))
    · exact hup.trans (add_le_add_right he₂ _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlow.sub he) (by simpa using hhigh.add he)
  · exact hbounds.mono fun _ h => h.1
  · exact hbounds.mono fun _ h => h.2

end
end ConfidenceBalls.TraceQuantile
