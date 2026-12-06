module

public import ConfidenceBalls.GaussianConditionalMiss

/-! Several competing anchor regressions at one diagnostic. Simultaneous
small coverage and width errors force the full convex-mixture loss,
including its between-label part. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory TraceGaussian TraceExperiment LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem separation_scale (H : Matrix κ κ ℝ) (p a : ι → ℝ) (w : ι→κ→ℝ) (s : ℝ) :
    separation (s•H) p (fun j => s*a j) w = s*separation H p a w := by
  have hh (v : κ→ℝ) : Gram.loss (s•H) v=s*Gram.loss H v := by
    simp [Gram.loss,Matrix.smul_mulVec,dotProduct_smul]
  simp only [separation,hh,mul_sub,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype κ] [DecidableEq κ] in
theorem diagGram_empirical [Nonempty ρ] (D : Matrix ρ κ ℝ) :
    Studies.diagGram D=(Fintype.card ρ:ℝ)•empirical D := by
  have hd : (Fintype.card ρ:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  change Studies.diagGram D=(Fintype.card ρ:ℝ)•((Fintype.card ρ:ℝ)⁻¹•scatter (fun r=>D r))
  rw [smul_smul,mul_inv_cancel₀ hd,one_smul,scatter_matrix (fun r=>D r)]
  rfl

theorem common_separation (d : ℕ→ℕ) [∀ n,NeZero (d n)] (hd : Tendsto (fun n => (d n:ℝ)) atTop atTop)
    {H : Matrix κ κ ℝ} (hH : H.PosSemidef) (V : ι→Matrix Unit Unit ℝ) (hV : ∀j,(V j).PosSemidef)
    (w : ι→κ→ℝ) (p a : ι→ℝ) (hp : ∀j,0≤p j) (h1 : ∑ j,p j=1) (ha : ∀j,a j<V j () ())
    (k : (n : ℕ) → Experiment.Rule (Matrix (Fin (d n)) κ ℝ) (E (Fin (d n)))) [∀n,IsMarkovKernel (k n)]
    (r : ℕ→ℝ) (hr : ∀n,0≤r n) {c : ℝ} (hc : ∀ᶠ n in atTop,r n^2≤(d n:ℝ)*c)
    (hw : Tendsto (fun n => ∫⁻ D : Matrix (Fin (d n)) κ ℝ,wideAt (k n) (ENNReal.ofReal (r n)) D
      ∂rows (Fin (d n)) H) atTop (𝓝 0))
    (hm : ∀ j,Tendsto (fun n => ∫⁻ X,failAt (k n) ⊤ (anchorData X)
      ∂rows (Fin (d n)) (regressionCov (V j) H (regressionWeight (w j)))) atTop (𝓝 0)) :
    separation H p a w ≤ c := by
  by_contra! h
  let U := {T : Matrix κ κ ℝ | c<separation T p a w}
  have hU : U∈𝓝 H := (continuous_separation p a w).continuousAt (lt_mem_nhds h)
  let outside (n : ℕ) := (rows (Fin (d n)) H) (empirical ⁻¹' Uᶜ)
  let wide (n : ℕ) := ∫⁻ D : Matrix (Fin (d n)) κ ℝ,wideAt (k n) (ENNReal.ofReal (r n)) D ∂rows (Fin (d n)) H
  let lo (j : ι) (n : ℕ) := (residualLaw (Fin (d n)) (V j)) {g | ‖g‖^2<(d n:ℝ)*a j}
  let miss (j : ι) (n : ℕ) := ∫⁻ X,failAt (k n) ⊤ (anchorData X) ∂rows (Fin (d n)) (regressionCov (V j) H (regressionWeight (w j)))
  have hb (j : ι) : Tendsto (fun n => lo j n+2*miss j n) atTop (𝓝 0) := by
    simpa [lo,miss] using (residual_lower_tail d hd (hV j) (ha j)).add
      (ENNReal.Tendsto.const_mul (hm j) (a := 2) (Or.inr (by norm_num)))
  have sum0 : Tendsto (fun n=>∑ j,(lo j n+2*miss j n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _=>hb j)
  have he : Tendsto (fun n=>outside n+(wide n+∑ j,(lo j n+2*miss j n))) atTop (𝓝 0) := by
    simpa [outside,wide] using (gram_neighborhood d hd hH hU).add (hw.add sum0)
  have hh : ∀ᶠ n in atTop,(1:ℝ≥0∞)≤outside n+(wide n+∑ j,(lo j n+2*miss j n)) := by
    filter_upwards [hc] with n hn
    let q : Measure (Matrix (Fin (d n)) κ ℝ) := rows (Fin (d n)) H
    let _ : IsProbabilityMeasure q := inferInstanceAs (IsProbabilityMeasure (rows (Fin (d n)) H))
    let bad := {D : Matrix (Fin (d n)) κ ℝ | r n ^2 < separation (Studies.diagGram D) p (fun j=>(d n:ℝ)*a j) w}
    have hs : (univ : Set (Matrix (Fin (d n)) κ ℝ)) ⊆ empirical ⁻¹' Uᶜ ∪ bad := by
      intro D _
      by_cases hD : empirical D∈U
      · right
        change r n^2 < separation (Studies.diagGram D) p (fun j=>(d n:ℝ)*a j) w
        rw [diagGram_empirical,Fintype.card_fin,separation_scale]
        exact hn.trans_lt (mul_lt_mul_of_pos_left hD (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (d n))))
      · exact Or.inl hD
    have hu := (measure_mono (μ := q) hs).trans (measure_union_le _ _)
    rw [measure_univ] at hu
    refine hu.trans (add_le_add le_rfl ?_)
    have hmix := gram_converse q (fun j=>residualLaw (Fin (d n)) (V j)) (fun j=>residual_symmetric (hV j))
      p (fun j=>(d n:ℝ)*a j) hp h1 w (k n) (hr n)
    have mm (j : ι) : miss j n=∫⁻ D : Matrix (Fin (d n)) κ ℝ,∫⁻ g,(k n) D
        (Experiment.failure (-(displacement D (w j)+g)) ⊤) ∂residualLaw (Fin (d n)) (V j) ∂q :=
      (regression_miss (hV j) hH (w j) (k n)).symm
    simp only [mm]
    exact hmix
  exact (not_le_of_gt (by norm_num : (0:ℝ≥0∞)<1)) (le_of_tendsto_of_tendsto tendsto_const_nhds he hh)

end
end ConfidenceBalls.MultiGaussian
