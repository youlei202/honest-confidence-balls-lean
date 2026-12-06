module

public import ConfidenceBalls.GaussianOrbitBasis

/-! Converse for arbitrary randomized tests on exact noncentral Gram orbits.
A single Gaussian reference works for any factorization with strict
realization cost. Mean factors may vary with the sample size. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem box_of_nhds {s : Set (Matrix κ κ ℝ)}
    (hs : s ∈ 𝓝[{H : Matrix κ κ ℝ | H.PosSemidef}] (1 : Matrix κ κ ℝ)) :
    ∃ η>0, ∀ H, H.PosSemidef → H∈box 1 η → H∈s := by
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
  let I : κ → κ → ℝ := (1 : Matrix κ κ ℝ)
  change U ∈ 𝓝 I at hU
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  refine ⟨r,hr,fun H hH hz => hsub ⟨hball ?_,hH⟩⟩
  apply (dist_pi_le_iff hr.le).mpr
  intro i
  apply (dist_pi_le_iff hr.le).mpr
  intro j
  exact hz i j

theorem shiftedRows_eq_observed {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (G : Matrix ι ι ℝ) (M : Matrix ρ ι ℝ) : shiftedRows G M=observed G M :=
  (add_means G M).map_eq.symm.trans (shift_rows G M).map_eq

set_option maxHeartbeats 420000 in
theorem orbit_reference (d : ℕ → ℕ) [∀ n, NeZero (d n)] (hd : Tendsto (fun n => (d n:ℝ)) atTop atTop)
    {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) (Y M : Matrix κ ι ℝ)
    (Mseq : ℕ → Matrix κ ι ℝ) (hM : Tendsto Mseq atTop (𝓝 M)) {a : ℝ}
    (hcost : divergence G T+factorTrace G (Y-M) 1/2 < a)
    (f : (n : ℕ) → (Fin (d n) → ι → ℝ) → ℝ≥0∞) (hf : ∀ n,Measurable (f n))
    (h1 : ∀ n X,f n X≤1) (C : ℝ≥0∞) (hC : C≠⊤)
    (hsmall : ∀ᶠ n in atTop, ∀ m : Matrix (Fin (d n)) ι ℝ, empirical m=(Mseq n)ᵀ*Mseq n →
      (∫⁻X,f n X ∂observed G m)≤C*SingleLower.ee (-a*(d n:ℝ))) :
    Tendsto (fun n => ∫⁻X,f n X ∂rows (Fin (d n)) (Yᵀ*Y+T)) atTop (𝓝 0) := by
  let cone := {H : Matrix κ κ ℝ | H.PosSemidef}
  let l := (atTop : Filter ℕ) ×ˢ (𝓝[cone] (1 : Matrix κ κ ℝ))
  have hs : Tendsto Prod.snd l (𝓝[cone] (1 : Matrix κ κ ℝ)) := tendsto_snd
  have hc := tendsto_nhdsWithin_iff.mp hs
  have hseq : Tendsto (fun z : ℕ × Matrix κ κ ℝ => Mseq z.1) l (𝓝 M) := hM.comp tendsto_fst
  have hn := orbitFactor_tendsto hc.1 hc.2 hseq
  have htm := (tendsto_const_nhds (x := Y)).sub hn
  have hp := htm.prodMk_nhds hc.1
  obtain ⟨u,hcu,hua⟩ := exists_between hcost
  let V := factorVariance G T (Y-M) 1+1
  have htv := ((continuous_factorVariance (κ := κ) G T).continuousAt (x := (Y-M,(1:Matrix κ κ ℝ)))).tendsto.comp hp
  simp only [Function.comp_def] at htv
  have htr := ((continuous_factorTrace (κ := κ) G).continuousAt (x := (Y-M,(1:Matrix κ κ ℝ)))).tendsto.comp hp
  simp only [Function.comp_def] at htr
  have htc := (tendsto_const_nhds (x := divergence G T)).add (htr.div_const 2)
  have htD : Tendsto (fun z : ℕ × Matrix κ κ ℝ => z.2.det) l (𝓝 1) := by
    simpa [Function.comp_def] using continuous_id.matrix_det.continuousAt.tendsto.comp hc.1
  have he := ((htD.eventually (eventually_ne_nhds one_ne_zero)).and
    (htc.eventually (ge_mem_nhds hcu))).and (htv.eventually (ge_mem_nhds (show _<V by dsimp [V];linarith)))
  obtain ⟨pa,hpa,pb,hpb,hab⟩ := eventually_prod_iff.mp he
  obtain ⟨η,hη,hbox⟩ := box_of_nhds (s := {H | pb H}) hpb
  apply factor_small d hd hG hT Y (fun n H => orbitFactor H (Mseq n)) hη hua
    (V := V) _ _ f hf h1 C hC
  · filter_upwards [hpa,hsmall] with n ha hm
    intro Z hZ
    have hh := empirical_psd Z
    have he := hab ha (hbox _ hh hZ)
    let m : Matrix (Fin (d n)) ι ℝ := Matrix.of (color (orbitFactor (empirical Z) (Mseq n))ᵀ Z)
    have hb := hm m (normalized_color_gram Z _ (hh.posDef_iff_det_ne_zero.mpr he.1.1))
    rw [← shiftedRows_eq_observed G m] at hb
    exact hb
  · filter_upwards [hpa] with n hn
    exact fun H hH hz => (hab hn (hbox H hH hz)).1.2
  · filter_upwards [hpa] with n hn
    exact fun H hH hz => (hab hn (hbox H hH hz)).2

end
end ConfidenceBalls.MultiGaussian
