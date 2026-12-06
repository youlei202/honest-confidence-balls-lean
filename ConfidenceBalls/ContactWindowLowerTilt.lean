module

public import ConfidenceBalls.ContactWindowLowerBox
public import ConfidenceBalls.ContactWindowBudget

/-! Exact Gaussian change of measure on a restricted set of diagnostic
Grams. The only exponent fluctuation is the component along the
supporting normal; fluctuations tangent to it cost nothing. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection TraceExperiment
open scoped ENNReal ProbabilityTheory Topology

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

theorem restricted_score_test [Nonempty ρ] {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef)
    (f : (ρ→ι→ℝ)→ℝ≥0∞) (hf : Measurable f) {B : Set (ρ→ι→ℝ)} (hB : MeasurableSet B) (a : ℝ)
    (scoreBound : ∀X∈B,(Fintype.card ρ:ℝ)*score G T (empirical X)≤a) :
    (∫⁻X in B,f X ∂rows ρ T)≤SingleLower.ee a*(∫⁻X,f X ∂rows ρ G) := by
  let c (X : ρ→ι→ℝ):=ENNReal.ofReal (exp ((Fintype.card ρ:ℝ)*score G T (empirical X)))
  have hc : Measurable c:=((measurable_const.mul ((continuous_score _ _).measurable.comp measurable_empirical)).exp).ennreal_ofReal
  rw [←wishart_tilt (ρ:=ρ) hG hT,setLIntegral_withDensity_eq_setLIntegral_mul _ hc hf hB]
  apply le_trans (setLIntegral_mono' hB (g:=fun X=>SingleLower.ee a*f X) (fun X hX=>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (scoreBound X hX))) _)) _
  rw [lintegral_const_mul _ hf]
  exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

theorem affine_score {G T : Matrix ι ι ℝ} (hT : T.PosDef) (D : Matrix ι ι ℝ) :
    score G T D=divergence G T+(dualNormal G T⁻¹*(D-T)).trace := by
  unfold score divergence dualNormal
  simp only [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT.det_pos.ne'),Matrix.trace_one]
  ring

theorem scaled_score [Nonempty ρ] {G T : Matrix ι ι ℝ} (hT : T.PosDef) {L : ℝ} (hL : 0<L)
    (X : ρ→ι→ℝ) :
    let v:=(Fintype.card ρ:ℝ)/L
    (Fintype.card ρ:ℝ)*score G T (empirical X)=
      L*(wishartCost v G (v • T)+(dualNormal G T⁻¹*(scaledGram L X-v • T)).trace) := by
  let d:ℝ:=Fintype.card ρ
  let v:=d/L
  have hd : 0<d:=by dsimp only [d];exact_mod_cast Fintype.card_pos
  have hv : 0<v:=div_pos hd hL
  change d*score G T (empirical X)=L*(wishartCost v G (v • T)+(dualNormal G T⁻¹*(scaledGram L X-v • T)).trace)
  rw [affine_score hT,cost_scale hT hv,scaled_empirical,←smul_sub,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,←mul_add,←mul_assoc]
  have hh : L*((Fintype.card ρ:ℝ)/L)=d := mul_div_cancel₀ _ hL.ne'
  rw [hh]

theorem tilted_box_test [Nonempty ρ] {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef)
    (f : (ρ→ι→ℝ)→ℝ≥0∞) (hf : Measurable f) {P : Set (ρ→ι→ℝ)} (hP : MeasurableSet P)
    {L z C : ℝ} (hL : 0<L) (hc : wishartCost ((Fintype.card ρ:ℝ)/L) G (((Fintype.card ρ:ℝ)/L) • T)=z)
    (hs : ∀X∈P,L*(dualNormal G T⁻¹*(scaledGram L X-((Fintype.card ρ:ℝ)/L) • T)).trace≤C) :
    (∫⁻X in P,f X ∂rows ρ T)≤SingleLower.ee (L*z+C)*(∫⁻X,f X ∂rows ρ G) := by
  apply restricted_score_test hG hT f hf hP
  intro X hx;rw [scaled_score hT hL,hc,mul_add]
  exact add_le_add le_rfl (hs X hx)

theorem budget_prefactor {L z C : ℝ} (hL : 0<L) :
    √L*exp (L*z+C)*exp (-L)=exp (C-(L*(1-z)-log L/2)) := by
  rw [show √L=exp (log L/2) by rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hL];congr 1;ring,←exp_add,←exp_add]
  congr 1;ring

theorem box_budget_tendsto {L z : ℕ→ℝ} {a : ℝ} (hL : Tendsto L atTop atTop)
    (h : Tendsto (fun n=>L n*(1-z n)-log (L n)/2) atTop atTop) :
    Tendsto (fun n=>√(L n)*exp (L n*z n+a)*exp (-L n)) atTop (𝓝 0) := by
  have hsub : Tendsto (fun n=>a-(L n*(1-z n)-log (L n)/2)) atTop atBot := by
    apply tendsto_atBot.mpr;intro t
    filter_upwards [h.eventually_ge_atTop (a-t)] with n hn
    change a-t≤L n*(1-z n)-log (L n)/2 at hn;linarith
  have ht:=tendsto_exp_atBot.comp hsub
  apply ht.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with n hn using (budget_prefactor (z:=z n) (C:=a) hn).symm

end
end ConfidenceBalls.Contact
