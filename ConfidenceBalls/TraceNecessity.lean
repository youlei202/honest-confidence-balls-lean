module

public import ConfidenceBalls.TracePosteriorBound

/-! Necessity of a nonvanishing trace fraction for a fixed proportional
gain in honest radius. A Gaussian ridge prior works at every dimension,
including when the covariance matrices have different eigenspaces. -/

@[expose] public section

namespace ConfidenceBalls.TraceExperiment

open MeasureTheory ProbabilityTheory Set Real Matrix Filter TraceGaussian TraceQuantile
open scoped ENNReal NNReal Topology

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem trusted_upper {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ)
    {L : ℝ} (hL : 0<L) :
    width C K L ≤ ENNReal.ofReal (normQuantile 0 (C+K*Kᵀ) L) := by
  let S := C+K*Kᵀ
  have hs : S.PosSemidef := hC.add (by simpa using Matrix.posSemidef_self_mul_conjTranspose K)
  let r := normQuantile 0 S L
  let c := ENNReal.ofReal r
  let f (z : E ι × E κ) := (z.1,c)
  have hf : Measurable f := measurable_fst.prodMk measurable_const
  let k := Kernel.deterministic f hf
  have hvalid : Experiment.valid (original C K) Prod.fst k univ c (ENNReal.ofReal (exp (-L))) := by
    rintro ⟨θ,b⟩ _
    rw [show k=Kernel.deterministic f hf from rfl,Measure.deterministic_comp_eq_map,Measure.map_apply hf
      (Experiment.measurable_failure _ _),← noise_law,Measure.map_apply (by unfold shifted; fun_prop)
      (hf (Experiment.measurable_failure _ _))]
    have hq : (multivariateGaussian (0:E ι) S) {g | r<‖g‖} ≤ ENNReal.ofReal (exp (-L)) := by
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (center_norm_tail hs hL)
    have hmeas : MeasurableSet {g : E ι | r<‖g‖} := measurableSet_lt measurable_const (by fun_prop)
    have he := (noise_first hC K b) ▸ (Measure.map_apply (μ := noise C K b) measurable_fst hmeas)
    apply (measure_mono (t := Prod.fst ⁻¹' {g : E ι | r<‖g‖}) ?_).trans
    · simpa only [← he] using hq
    · rintro ⟨u,d⟩ hh
      change r<‖u‖
      have hh' : c<edist (θ+u) θ := by simpa [f,shifted,Experiment.failure] using hh
      rw [edist_dist,dist_eq_norm,add_sub_cancel_left] at hh'
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (center_norm_nonneg hs hL)).mp hh'
  apply sInf_le
  exact ⟨k,inferInstance,Experiment.valid_mono hvalid Subset.rfl le_top,
    Experiment.valid_mono hvalid (subset_univ _) le_rfl⟩

theorem trusted_ratio_le {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ) {L : ℝ}
    (hL : 0<L) : (width C K L).toReal/normQuantile 0 (C+K*Kᵀ) L ≤ 1 := by
  let q := normQuantile 0 (C+K*Kᵀ) L
  have hq : 0≤q := center_norm_nonneg (hC.add (by simpa using Matrix.posSemidef_self_mul_conjTranspose K)) hL
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (trusted_upper hC K hL)
  rw [ENNReal.toReal_ofReal hq] at h
  by_cases h0 : q=0
  · change _/q≤1
    simp [h0]
  exact (div_le_one (lt_of_le_of_ne hq (Ne.symm h0))).mpr h

private theorem target_nonzero {C : Matrix ι ι ℝ} (h : C≠0) : ∃ u : E ι, u≠0 := by
  have hne : Nonempty ι := by
    by_contra hn
    have := not_nonempty_iff.mp hn
    exact h (Subsingleton.elim _ _)
  let i := Classical.choice hne
  refine ⟨EuclideanSpace.single i (1:ℝ),?_⟩
  intro he
  have hg := congrArg (fun x : E ι => x i) he
  simp [i] at hg

private theorem no_gain_positive (I J : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    (C : (n : ℕ) → Matrix (I n) (I n) ℝ) (K : (n : ℕ) → Matrix (I n) (J n) ℝ)
    (hC : ∀ n, (C n).PosSemidef) (hn : ∀ n, C n+K n*(K n)ᵀ≠0)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hp : ∀ n, 0<L n)
    (hr : Tendsto (fun n => (K n*(K n)ᵀ).trace/scale (C n+K n*(K n)ᵀ) (L n)) atTop (𝓝 0)) :
    Tendsto (fun n => (width (C n) (K n) (L n)).toReal/normQuantile 0 (C n+K n*(K n)ᵀ) (L n))
      atTop (𝓝 1) := by
  let S n := C n+K n*(K n)ᵀ
  let T n := (K n*(K n)ᵀ).trace
  let Q n := scale (S n) (L n)
  let r n := T n/Q n
  let t n := TraceRidge.ridgeTime (L n) (Q n) (r n)
  let A n := C n+TraceRidge.gain (K n) (t n)
  let D n := TraceRidge.residual (K n) (t n)
  let ℓ n := L n-t n*T n/2-log 9
  have hs n : (S n).PosSemidef := (hC n).add (by simpa using Matrix.posSemidef_self_mul_conjTranspose (K n))
  have hQ n : 0<Q n := add_pos_of_pos_of_nonneg (positive_trace (hs n) (hn n)) (mul_nonneg (hp n).le (norm_nonneg _))
  have hctrl n := TraceRidge.ridge_controls (K n) (hp n) (hQ n)
  have ht n : 0<t n := (hctrl n).1
  have hA n : (A n).PosSemidef := (hC n).add (TraceRidge.gain_psd _ (ht n))
  have hD n : (D n).PosSemidef := TraceRidge.residual_psd _ (ht n)
  have hsplit n : A n+D n=S n := by
    dsimp [A,D,S]
    rw [add_assoc,← TraceRidge.cov_split]
  have hcost : Tendsto (fun n => t n*T n/L n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => ?_) (fun n => ?_) (by simpa using hr.sqrt)
    · simpa only [TraceRidge.sum_excess] using (hctrl n).2.2.1
    · simpa only [TraceRidge.sum_excess] using (hctrl n).2.2.2.1
  have hrec : Tendsto (fun n => 1/L n) atTop (𝓝 0) := by simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hL
  have hl : Tendsto (fun n => ℓ n/L n) atTop (𝓝 1) := by
    have hh := ((tendsto_const_nhds (x := (1:ℝ))).sub (hcost.div_const 2)).sub (hrec.const_mul (log 9))
    simp only [zero_div,mul_zero,sub_zero] at hh
    apply hh.congr
    intro n
    dsimp [ℓ]
    field_simp [(hp n).ne']
  have hloss : Tendsto (fun n => scale (D n) (L n)/scale (A n+D n) (L n)) atTop (𝓝 0) := by
    simp_rw [hsplit]
    have hsq : Tendsto (fun n => √(r n)) atTop (𝓝 0) := by simpa [r,T,Q,S] using hr.sqrt
    have hu := (hr.add hsq).add hrec
    simp only [zero_add] at hu
    apply squeeze_zero (fun n => div_nonneg (scale_nonneg (hD _) (hp n).le) (hQ n).le)
      (fun n => (hctrl n).2.2.2.2) hu
  have hlo := deletion_stability I A D hA hD (fun n => (hsplit n) ▸ hn n) L ℓ hL hl hloss
  simp_rw [hsplit] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro n
    have hq := center_norm_nonneg (hs n) (hp n)
    apply div_le_div_of_nonneg_right _ hq
    obtain ⟨u,hu⟩ := target_nonzero (hn n)
    have hne := (trusted_upper (hC n) (K n) (hp n)).trans_lt ENNReal.ofReal_lt_top
    have hh := ENNReal.toReal_mono hne.ne (ridge_lower (hC n) (K n) u hu (L n) (ht n))
    by_cases hpos : 0 ≤ normQuantile 0 (A n) (ℓ n)
    · rwa [ENNReal.toReal_ofReal hpos] at hh
    exact (le_of_not_ge hpos).trans ENNReal.toReal_nonneg
  · exact fun n => trusted_ratio_le (hC n) (K n) (hp n)

theorem no_gain_of_vanishing (I J : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    (C : (n : ℕ) → Matrix (I n) (I n) ℝ) (K : (n : ℕ) → Matrix (I n) (J n) ℝ)
    (hC : ∀ n, (C n).PosSemidef) (hn : ∀ n, C n+K n*(K n)ᵀ≠0)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hr : Tendsto (fun n => (K n*(K n)ᵀ).trace/scale (C n+K n*(K n)ᵀ) (L n)) atTop (𝓝 0)) :
    Tendsto (fun n => (width (C n) (K n) (L n)).toReal/normQuantile 0 (C n+K n*(K n)ᵀ) (L n))
      atTop (𝓝 1) := by
  let H n := max (L n) 1
  have he : H =ᶠ[atTop] L := (hL.eventually_ge_atTop 1).mono fun n hn => max_eq_left hn
  have h' := no_gain_positive I J C K hC hn H (hL.congr' he.symm)
    (fun n => zero_lt_one.trans_le (le_max_right ..)) (hr.congr' (he.symm.mono fun _ hx => by rw [hx]))
  exact h'.congr' (he.mono fun _ hx => by rw [hx])

end
end ConfidenceBalls.TraceExperiment
