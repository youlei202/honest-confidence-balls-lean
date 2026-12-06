module

public import ConfidenceBalls.MultiWishartEnergy

/-! Dimension-dependent critical pivot for a central Wishart cost plus
independent Gaussian noise in a fixed-dimensional subspace. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι ρ γ : Type*} [Fintype ι] [Fintype ρ] [Fintype γ] [DecidableEq ι]

def jointBad (ρ γ : Type*) [Fintype ρ] [Fintype γ] (G : Matrix ι ι ℝ) (b : ℝ) :
    Set ((ρ→ι→ℝ) × (γ→ℝ)) :=
  {p | empirical p.1 ∈ bad G (b-noiseEnergy p.2/(Fintype.card ρ:ℝ))}

theorem combined_upper (γ : Type*) [Fintype γ] {G : Matrix ι ι ℝ} (hG : G.PosDef) {a b : ℝ} (hab : a<b) :
    ∃ C : ℝ, 0<C ∧ ∀ {ρ : Type*} [Fintype ρ] [Nonempty ρ],
      (splitLaw ρ γ G).real (jointBad ρ γ G b) ≤ C*exp (-(Fintype.card ρ:ℝ)*a) := by
  obtain ⟨s,_,hs,J,hJ⟩:=combined_cover hG hab
  let k := (Fintype.card γ : ℝ)*log (1-s)⁻¹/2
  refine ⟨((J.card:ℝ)+1)*exp k,by positivity,?_⟩
  intro ρ _ _
  let d : ℝ := Fintype.card ρ
  have hd : 0<d := by dsimp [d];exact_mod_cast Fintype.card_pos
  let f (T : Test ι) := {p : (ρ→ι→ℝ) × (γ→ℝ) | d*a<d*score G T.val (empirical p.1)+s*noiseEnergy p.2}
  have hsub : jointBad ρ γ G b ⊆ ⋃T∈J, f T := by
    intro p hp
    obtain ⟨T,ht,hv⟩ := hJ p.1 (noiseEnergy p.2/d) (div_nonneg (noiseEnergy_nonneg _) hd.le) hp
    refine mem_iUnion.mpr ⟨T,mem_iUnion.mpr ⟨ht,?_⟩⟩
    change d*a<d*score G T.val (empirical p.1)+s*noiseEnergy p.2
    have hh := mul_lt_mul_of_pos_left hv hd
    rw [mul_add,mul_left_comm d s,mul_div_cancel₀ _ hd.ne'] at hh
    exact hh
  apply (measureReal_mono hsub (measure_ne_top (splitLaw ρ γ G) _)).trans
  apply (measureReal_biUnion_finset_le J f).trans
  calc
    _ ≤ ∑ _T∈J, exp (k-d*a) := Finset.sum_le_sum (fun T _=>combined_tilt hG T.property hs a)
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,sub_eq_add_neg,exp_add,neg_mul]
      change _≤((J.card:ℝ)+1)*exp k*exp (-(d*a))
      nlinarith [exp_pos k, exp_pos (-(d*a)),mul_pos (exp_pos k) (exp_pos (-(d*a)))]

theorem combined_calibration (γ : Type*) [Fintype γ] {G : Matrix ι ι ℝ} (hG : G.PosDef) {q η : ℝ} (hη : 0<η) :
    ∃ d₀ : ℕ, ∀ {ρ : Type*} [Fintype ρ] [Nonempty ρ], d₀≤Fintype.card ρ →
      (splitLaw ρ γ G).real (jointBad ρ γ G (q+η)) ≤ exp (-(Fintype.card ρ:ℝ)*q) := by
  obtain ⟨C,hC,h⟩:=combined_upper γ hG (a := q+η/2) (b := q+η) (by linarith)
  obtain ⟨d₀,hd₀⟩:=exists_nat_ge (2*log C/η)
  refine ⟨d₀,?_⟩
  intro ρ _ _ hd
  have hc : 2*log C≤(Fintype.card ρ:ℝ)*η := (div_le_iff₀ hη).mp
    (hd₀.trans (by exact_mod_cast hd))
  apply (h (ρ := ρ)).trans
  conv_lhs => lhs;rw [← exp_log hC]
  rw [← exp_add];apply exp_le_exp.mpr;linarith

def pivotOverflow (ρ γ : Type*) [Fintype ρ] [Fintype γ] (G : Matrix ι ι ℝ) (L c : ℝ) :
    Set ((ρ→ι→ℝ) × (γ→ℝ)) :=
  {p | ¬(scaledGram L p.1).PosDef ∨ c≤wishartCost ((Fintype.card ρ:ℝ)/L) G (scaledGram L p.1)+noiseEnergy p.2/L}

theorem pivot_subset [Nonempty ρ] (G : Matrix ι ι ℝ) {L b c : ℝ} (hL : 0<L)
    (hb : ((Fintype.card ρ:ℝ)/L)*b≤c) : pivotOverflow ρ γ G L c ⊆ jointBad ρ γ G b := by
  intro p hX
  change empirical p.1∈bad G (b-noiseEnergy p.2/(Fintype.card ρ:ℝ))
  rw [mem_bad (empirical_psd _)]
  by_cases hp : (empirical p.1).PosDef
  · right
    let d : ℝ := Fintype.card ρ
    let a := d/L
    have hd : 0<d := by dsimp [d]; exact_mod_cast Fintype.card_pos
    have ha : 0<a := div_pos hd hL
    change ¬(scaledGram L p.1).PosDef ∨ c≤wishartCost a G (scaledGram L p.1)+noiseEnergy p.2/L at hX
    rw [scaled_empirical] at hX
    have hh := hX.resolve_left (not_not.mpr (hp.smul ha))
    rw [cost_scale hp ha] at hh
    have he : a*(noiseEnergy p.2/d)=noiseEnergy p.2/L := by dsimp [a];field_simp
    apply le_of_mul_le_mul_left (a := a) _ ha
    change a*(b-noiseEnergy p.2/d)≤_
    rw [mul_sub,he];change a*b≤c at hb;linarith
  · exact Or.inl hp

theorem pivot_fixed (γ : Type*) [Fintype γ] {G : Matrix ι ι ℝ} (hG : G.PosDef) (d : ℕ→ℕ) (L : ℕ→ℝ)
    {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (ha : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {η : ℝ} (hη : 0<η) :
    ∀ᶠ n in atTop, (splitLaw (Fin (d n)) γ G).real (pivotOverflow (Fin (d n)) γ G (L n) (1+η))≤exp (-L n) := by
  let q := τ⁻¹
  have hq : 0<q := inv_pos.mpr hτ
  let q₁ := q*(1+η/4)
  let q₂ := q*(1+η/2)
  have he : 0<q₂-q₁ := by dsimp [q₁,q₂]; nlinarith [mul_pos hq hη]
  obtain ⟨d₀,hd₀⟩:=combined_calibration γ hG (q := q₁) he
  have hr : Tendsto (fun n=>L n/(d n:ℝ)) atTop (𝓝 q) := by simpa only [inv_div] using ha.inv₀ hτ.ne'
  have hu : ∀ᶠ n in atTop, L n/(d n:ℝ)<q₁ := hr.eventually (gt_mem_nhds (by dsimp [q₁];nlinarith [mul_pos hq hη]))
  have hd : Tendsto (fun n=>(d n:ℝ)) atTop atTop := by
    apply (ha.pos_mul_atTop hτ hL).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    field_simp
  have hs : ∀ᶠ n in atTop, (d n:ℝ)/L n*q₂<1+η := by
    apply ((ha.mul_const q₂).eventually (gt_mem_nhds ?_))
    change τ*(τ⁻¹*(1+η/2))<1+η
    rw [← mul_assoc,mul_inv_cancel₀ hτ.ne',one_mul];linarith
  filter_upwards [hu,hs,hL.eventually_gt_atTop 0,hd.eventually_gt_atTop (d₀:ℝ)] with n h1 h2 hLn hdn
  have hn : 0<d n := by exact_mod_cast (show (0:ℝ)<d n from (Nat.cast_nonneg d₀).trans_lt hdn)
  let _ : NeZero (d n) := ⟨hn.ne'⟩
  have hdle : d₀≤Fintype.card (Fin (d n)) := by rw [Fintype.card_fin];exact_mod_cast hdn.le
  have hb := hd₀ (ρ := Fin (d n)) hdle
  rw [show q₁+(q₂-q₁)=q₂ by ring,Fintype.card_fin] at hb
  apply (measureReal_mono (pivot_subset G hLn (b := q₂) (by simpa only [Fintype.card_fin] using h2.le))
    (measure_ne_top (splitLaw (Fin (d n)) γ G) _)).trans
  apply hb.trans
  apply exp_le_exp.mpr
  linarith [(div_lt_iff₀ (by exact_mod_cast hn : (0:ℝ)<d n)).mp h1]

theorem pivot_unit (γ : Type*) [Fintype γ] {G : Matrix ι ι ℝ} (hG : G.PosDef) (d : ℕ→ℕ) (L : ℕ→ℝ)
    {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (ha : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) :
    ∃ Q : ℕ→ℝ, Tendsto Q atTop (𝓝 1) ∧ (∀ n,1<Q n) ∧
      ∀ᶠ n in atTop, (splitLaw (Fin (d n)) γ G).real (pivotOverflow (Fin (d n)) γ G (L n) (Q n))≤exp (-L n) := by
  classical
  let e (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have he (k : ℕ) : 0<e k := by dsimp [e];positivity
  have h (k : ℕ) := eventually_atTop.1 (pivot_fixed γ hG d L hτ hL ha (he k))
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
