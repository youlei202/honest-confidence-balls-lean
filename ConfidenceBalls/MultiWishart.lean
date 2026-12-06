module

public import ConfidenceBalls.MultiWishartCalibration

/-! The covariance rate in the manuscript's units. A single vanishing
inflation of the unit budget achieves true error probability exp(-L)
throughout the full central Gram cone. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

def scaledGram (L : ℝ) (X : ρ → ι → ℝ) := L⁻¹ • scatter X

/-- The expanded log determinant is log(det S / (a^k det G)). -/
def wishartCost (a : ℝ) (G S : Matrix ι ι ℝ) :=
  ((G⁻¹*S).trace-a*(Fintype.card ι : ℝ)-a*(log S.det-log G.det-(Fintype.card ι : ℝ)*log a))/2

theorem cost_scale {G T : Matrix ι ι ℝ} (hT : T.PosDef) {a : ℝ} (ha : 0<a) :
    wishartCost a G (a • T)=a*divergence G T := by
  rw [wishartCost,divergence,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Matrix.det_smul,
    log_mul (pow_ne_zero _ ha.ne') hT.det_pos.ne',log_pow]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem scaled_empirical [Nonempty ρ] (L : ℝ) (X : ρ → ι → ℝ) :
    scaledGram L X=((Fintype.card ρ:ℝ)/L) • empirical X := by
  have hd : (Fintype.card ρ:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [scaledGram,empirical,smul_smul]
  congr 1; field_simp

def overflow (ρ : Type*) [Fintype ρ] (G : Matrix ι ι ℝ) (L c : ℝ) : Set (ρ → ι → ℝ) :=
  {X | ¬(scaledGram L X).PosDef ∨ c≤wishartCost ((Fintype.card ρ:ℝ)/L) G (scaledGram L X)}

theorem overflow_subset [Nonempty ρ] (G : Matrix ι ι ℝ) {L b c : ℝ} (hL : 0<L)
    (hb : ((Fintype.card ρ:ℝ)/L)*b≤c) : overflow ρ G L c ⊆ empirical ⁻¹' bad G b := by
  intro X hX
  rw [Set.mem_preimage,mem_bad (empirical_psd X)]
  by_cases hp : (empirical X).PosDef
  · right
    let a := (Fintype.card ρ:ℝ)/L
    have ha : 0<a := div_pos (by exact_mod_cast Fintype.card_pos) hL
    change ¬(scaledGram L X).PosDef ∨ c≤wishartCost a G (scaledGram L X) at hX
    rw [scaled_empirical] at hX
    have hh := hX.resolve_left (not_not.mpr (hp.smul ha))
    rw [cost_scale hp ha] at hh
    exact le_of_mul_le_mul_left (hb.trans hh) ha
  · exact Or.inl hp

/-- Local finite-sample error in L units at every moving covariance aT,
where a is the exact ratio d/L. -/
theorem scaled_local [Nonempty ρ] {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) {L ε : ℝ}
    (hL : 0<L) (hε : 0<ε) :
    let d : ℝ := Fintype.card ρ
    let a := d/L
    let W := wishartCost a G (a • T)
    let P := (rows ρ G).real ((scaledGram L) ⁻¹' box (a • T) (a*ε))
    exp (-L*(W+a*slope G T*ε))*(1-varianceSum T/(d*ε^2)) ≤ P ∧
    P ≤ exp (-L*(W-a*slope G T*ε)) := by
  let d : ℝ := Fintype.card ρ
  let a := d/L
  have hd : 0<d := by dsimp [d];exact_mod_cast Fintype.card_pos
  have ha : 0<a := div_pos hd hL
  have he : (scaledGram L) ⁻¹' box (a • T) (a*ε)=(empirical : (ρ→ι→ℝ)→_) ⁻¹' box T ε := by
    ext X
    change (∀i j, |scaledGram L X i j-(a • T) i j|≤a*ε) ↔ _
    rw [scaled_empirical]
    change (∀i j, |a*(empirical X i j)-a*T i j|≤a*ε) ↔ ∀i j, |empirical X i j-T i j|≤ε
    simp_rw [← mul_sub,abs_mul,abs_of_pos ha,mul_le_mul_iff_right₀ ha]
  obtain ⟨hl,hu⟩:=local_probability (ρ := ρ) hG hT hε
  dsimp only
  change _≤(rows ρ G).real ((scaledGram L) ⁻¹' box (a • T) (a*ε)) ∧ _
  rw [he,cost_scale hT ha]
  have hid : L*a=d := by dsimp [a];field_simp
  have h1 : -L*(a*divergence G T+a*slope G T*ε) = -d*(divergence G T+slope G T*ε) := by
    rw [← hid];ring
  have h2 : -L*(a*divergence G T-a*slope G T*ε) = -d*(divergence G T-slope G T*ε) := by
    rw [← hid];ring
  change exp (-L*(a*divergence G T+a*slope G T*ε))*_ ≤ _ ∧ _ ≤ exp (-L*(a*divergence G T-a*slope G T*ε))
  rw [h1,h2]
  exact ⟨hl,hu⟩

private theorem fixed_inflation {G : Matrix ι ι ℝ} (hG : G.PosDef) (d : ℕ→ℕ) (L : ℕ→ℝ)
    {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (ha : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {η : ℝ} (hη : 0<η) :
    ∀ᶠ n in atTop, (rows (Fin (d n)) G).real (overflow (Fin (d n)) G (L n) (1+η))≤exp (-L n) := by
  let q := τ⁻¹
  have hq : 0<q := inv_pos.mpr hτ
  let q₁ := q*(1+η/4)
  let q₂ := q*(1+η/2)
  have he : 0<q₂-q₁ := by dsimp [q₁,q₂]; nlinarith [mul_pos hq hη]
  obtain ⟨d₀,hd₀⟩:=global_calibration hG (q := q₁) he
  have hratio : Tendsto (fun n=>L n/(d n:ℝ)) atTop (𝓝 q) := by simpa only [inv_div] using ha.inv₀ hτ.ne'
  have hu : ∀ᶠ n in atTop, L n/(d n:ℝ)<q₁ := hratio.eventually (gt_mem_nhds (by dsimp [q₁];nlinarith [mul_pos hq hη]))
  have hd : Tendsto (fun n=>(d n:ℝ)) atTop atTop := by
    apply (ha.pos_mul_atTop hτ hL).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    field_simp
  have hs : ∀ᶠ n in atTop, (d n:ℝ)/L n*q₂<1+η := by
    apply ((ha.mul_const q₂).eventually (gt_mem_nhds ?_))
    change τ*(τ⁻¹*(1+η/2))<1+η
    rw [← mul_assoc,mul_inv_cancel₀ hτ.ne',one_mul];linarith
  filter_upwards [hu,hs,hL.eventually_gt_atTop 0,hd.eventually_gt_atTop (d₀:ℝ)] with n h1 h2 hLn hdn
  have hdpos : 0<d n := by exact_mod_cast (show (0:ℝ)<d n from (Nat.cast_nonneg d₀).trans_lt hdn)
  let _ : NeZero (d n) := ⟨hdpos.ne'⟩
  have hdle : d₀≤Fintype.card (Fin (d n)) := by rw [Fintype.card_fin];exact_mod_cast hdn.le
  have hb := hd₀ (ρ := Fin (d n)) hdle
  rw [show q₁+(q₂-q₁)=q₂ by ring,Fintype.card_fin] at hb
  apply (measureReal_mono (overflow_subset G hLn (b := q₂) (by simpa only [Fintype.card_fin] using h2.le))
    (measure_ne_top (rows (Fin (d n)) G) _)).trans
  apply hb.trans
  apply exp_le_exp.mpr
  linarith [(div_lt_iff₀ (by exact_mod_cast hdpos : (0:ℝ)<d n)).mp h1]

/-- A single honest sequence of thresholds tends to exactly the unit
budget across arbitrary positive limiting dimension ratios. -/
theorem unit_calibration {G : Matrix ι ι ℝ} (hG : G.PosDef) (d : ℕ→ℕ) (L : ℕ→ℝ)
    {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (ha : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) :
    ∃ Q : ℕ→ℝ, Tendsto Q atTop (𝓝 1) ∧ (∀ n,1<Q n) ∧
      ∀ᶠ n in atTop, (rows (Fin (d n)) G).real (overflow (Fin (d n)) G (L n) (Q n))≤exp (-L n) := by
  classical
  let e (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have he (k : ℕ) : 0<e k := by dsimp [e];positivity
  have h (k : ℕ) := eventually_atTop.1 (fixed_inflation hG d L hτ hL ha (he k))
  choose N hN using h
  let j (n : ℕ) := Nat.findGreatest (fun k=>N k≤n) n
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (N k)] with n hkn hNn
    exact Nat.le_findGreatest hkn hNn
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n=>1+e (j n),by simpa using (he0.comp hj).const_add 1,fun n=>by linarith [he (j n)],?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  exact hN (j n) n (Nat.findGreatest_spec (P := fun k=>N k≤n) (Nat.zero_le n) hn)

end
end ConfidenceBalls.MultiGaussian
