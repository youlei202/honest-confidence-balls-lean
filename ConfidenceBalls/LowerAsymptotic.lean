module

public import ConfidenceBalls.LowerSelection
public import ConfidenceBalls.RankFactor

@[expose] public section

/-!
# Uniform low-rank radius bounds

The latent dimension and all three spaces may vary along the sequence. Once
the rank and confidence level pass the indicated asymptotic calibration,
the bounds at that index hold for every linear design and all closed full
models and nominal faces with the stated homogeneity. The multiplicative
inequalities remain meaningful when the design radius vanishes.
-/

open Set MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal Topology

namespace ConfidenceBalls.LowDesign

private theorem low_rank_norm_tail (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {L η : ℝ} (hL : 0 < L)
    (hη : 0 < η) (h : (GaussianNorm.law (0 : Fin (Module.finrank ℝ V) → ℝ)).real
      {x | 2*(1+η)*L ≤ GaussianNorm.normSq x} ≤ exp (-L)) :
    (stdGaussian V) {g | (1+η)*√(2*L) < ‖g‖} ≤ ENNReal.ofReal (exp (-L)) := calc
  _ ≤ (stdGaussian V) {g | ‖g‖^2 ∈ Ici (2*(1+η)*L)} := by
    apply measure_mono
    intro g hg
    change (1+η)*√(2*L) < ‖g‖ at hg
    change 2*(1+η)*L ≤ ‖g‖^2
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (1+η)*√(2*L)) hg.le 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    nlinarith only [hsq, mul_nonneg (mul_nonneg hη.le (by linarith : 0 ≤ 1+η)) hL.le]
  _ = (GaussianNorm.law (0 : Fin (Module.finrank ℝ V) → ℝ))
      {x | GaussianNorm.normSq x ∈ Ici (2*(1+η)*L)} :=
    RankFactor.radial_law _ measurableSet_Ici
  _ ≤ _ := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h

section Cutoff

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]

/-- A positive integer radius for a prescribed tail budget. The extra unit
allows uniform positive rescaling even for a zero-rank Gaussian. -/
private noncomputable def normCutoff (μ : Measure V) (δ : ℝ≥0∞) : ℕ :=
  sInf {j : ℕ | μ {x | (j : ℝ) < ‖x‖} ≤ δ} + 1

private theorem normCutoff_valid (μ : Measure V) [IsFiniteMeasure μ] {δ : ℝ≥0∞}
    (hδ : 0 < δ) : μ {x | (normCutoff μ δ : ℝ) < ‖x‖} ≤ δ := by
  let K (j : ℕ) := {x : V | (j : ℝ) < ‖x‖}
  have hanti : Antitone K := by
    intro i j hij x hx
    exact (Nat.cast_le.mpr hij : (i : ℝ) ≤ j).trans_lt (show (j : ℝ) < ‖x‖ from hx)
  have hint : ⋂ j, K j = ∅ := by
    apply subset_empty_iff.mp
    intro x hx
    obtain ⟨j, hj⟩ := exists_nat_ge ‖x‖
    exact (not_lt.mpr hj ((mem_iInter.mp hx) j)).elim
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun j ↦ (measurableSet_lt measurable_const (by fun_prop : Measurable (norm : V → ℝ))).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hint, measure_empty] at hlim
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  let good := {i : ℕ | μ (K i) ≤ δ}
  have hgood : good.Nonempty := ⟨j, (show μ (K j) < δ from hj).le⟩
  exact (measure_mono (hanti (Nat.le_succ (sInf good)))).trans (Nat.sInf_mem hgood)

omit [BorelSpace V] in
private theorem normCutoff_le (μ : Measure V) {δ : ℝ≥0∞} {t : ℝ} (ht : 0 ≤ t)
    (h : μ {x | t < ‖x‖} ≤ δ) : (normCutoff μ δ : ℝ) ≤ t + 2 := by
  let good := {j : ℕ | μ {x | (j : ℝ) < ‖x‖} ≤ δ}
  have hceil : ⌈t⌉₊ ∈ good :=
    (measure_mono (fun _ hx ↦ (Nat.le_ceil t).trans_lt hx)).trans h
  have hnat : ((sInf good : ℕ) : ℝ) ≤ (⌈t⌉₊ : ℝ) := Nat.cast_le.mpr (Nat.sInf_le hceil)
  change ((sInf good + 1 : ℕ) : ℝ) ≤ t + 2
  push_cast
  linarith [Nat.ceil_lt_add_one ht]

end Cutoff

variable (G O E : ℕ → Type*)
  [∀ n, NormedAddCommGroup (G n)] [∀ n, InnerProductSpace ℝ (G n)]
  [∀ n, MeasurableSpace (G n)] [∀ n, BorelSpace (G n)] [∀ n, FiniteDimensional ℝ (G n)]
  [∀ n, NormedAddCommGroup (O n)] [∀ n, NormedSpace ℝ (O n)]
  [∀ n, MeasurableSpace (O n)] [∀ n, BorelSpace (O n)]
  [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
  [∀ n, TopologicalSpace.SeparableSpace (E n)]

/-- Uniform first-order squeeze of Theorem `p:lowgeo` in noise units.
The experimental radius takes an infimum over arbitrary Markov rules.
The index after which both inequalities hold is independent of the noise
factor, target map and reliability faces. -/
theorem low_rank_squeeze (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hrank : Tendsto (fun n ↦ (Module.finrank ℝ (G n) : ℝ) / L n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∀ᶠ n in atTop, ∀ (A : G n →L[ℝ] O n) (T : O n →L[ℝ] E n) (M J : Set (O n)),
      IsClosed M → J ⊆ M → homogeneous M → homogeneous J →
      let D := designRadius A T M J 1
      let R := Experiment.radius (observationLaw A) T M J (ENNReal.ofReal (exp (-L n)))
      ENNReal.ofReal ((1 - η) * √(2 * L n) * D) ≤ R ∧
        R ≤ ENNReal.ofReal ((1 + η) * √(2 * L n) * D) := by
  let d (n : ℕ) := Module.finrank ℝ (G n)
  have hLpos : ∀ᶠ n in atTop, 0 < L n := hL.eventually_gt_atTop 0
  filter_upwards [hLpos, LowRankTails.rank_upper_eventually d L hLpos hrank hη,
    LowRankTails.witness_calibration d L hL hrank hη hη'] with n hn hu hl
  intro A T M J hclosed hsub hhom hnom
  let s := √(2 * L n)
  let q := -((1 - η / 2) * s)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hlo : 0 < (1 - η) * s := mul_pos (sub_pos.mpr hη') hs
  have hhi : 0 < (1 + η) * s := by positivity
  have hcdf (x : ℝ) : ENNReal.ofReal ((gaussianReal 0 1).real (Iic x)) =
      LowerBounds.standardNormalCDF x := ofReal_measureReal
  have hδ : ENNReal.ofReal (exp (-L n)) ≤ LowerBounds.standardNormalCDF q :=
    (ENNReal.ofReal_le_ofReal hl.1).trans_eq (hcdf q)
  have hcard : ((Module.finrank ℝ (T.comp A).toLinearMap.range + 2 : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal ((d n : ℝ) + 2) := by
    have heq : ENNReal.ofReal ((d n : ℝ) + 2) = ((d n + 2 : ℕ) : ℝ≥0∞) := by
      norm_cast
    rw [heq]
    exact Nat.cast_le.mpr (Nat.add_le_add_right (T.comp A).toLinearMap.finrank_range_le _)
  have hbudget : (Module.finrank ℝ (T.comp A).toLinearMap.range + 2 : ℕ) *
      LowerBounds.standardNormalCDF (q + (1 - η) * s) < 1 := calc
    _ ≤ ENNReal.ofReal ((d n : ℝ) + 2) * LowerBounds.standardNormalCDF (q + (1 - η) * s) :=
      mul_le_mul_left hcard _
    _ = ENNReal.ofReal (((d n : ℝ) + 2) * (gaussianReal 0 1).real (Iic (q + (1-η)*s))) := by
      rw [ENNReal.ofReal_mul (by positivity), hcdf]
    _ < 1 := ENNReal.ofReal_lt_one.mpr hl.2
  have htail := low_rank_norm_tail (G n) hn hη hu
  have hlow := radius_lower A T M J hδ hbudget
  have hupp := radius_upper A T hclosed hsub hhi.le _ htail
  have hscale {b : ℝ} (hb : 0 < b) :
      designRadius A T M J b = b * designRadius A T M J 1 := by
    simpa only [mul_one] using designRadius_scale A T hhom hnom (t := 1) hb
  exact ⟨by simpa only [hscale hlo] using hlow, by simpa only [hscale hhi] using hupp⟩

/-- A single sequence of honest procedures attains the upper side of
`low_rank_squeeze`. Each procedure is chosen before its nominal face and
before the requested asymptotic tolerance. The eventual index works for
all linear maps and full models at that index. -/
theorem simultaneous_low_rank [∀ n, CompleteSpace (E n)]
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hrank : Tendsto (fun n ↦ (Module.finrank ℝ (G n) : ℝ) / L n) atTop (𝓝 0)) :
    ∃ κ : (n : ℕ) → (G n →L[ℝ] O n) → (O n →L[ℝ] E n) →
        {M : Set (O n) // IsClosed M} → Experiment.Rule (O n) (E n),
      (∀ n (A : G n →L[ℝ] O n) (T : O n →L[ℝ] E n) (M : {M : Set (O n) // IsClosed M}), IsMarkovKernel (κ n A T M) ∧ Experiment.valid (observationLaw A) T
        (κ n A T M) M.val ⊤ (ENNReal.ofReal (exp (-L n)))) ∧
      ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n in atTop,
        ∀ (A : G n →L[ℝ] O n) (T : O n →L[ℝ] E n) (M : {M : Set (O n) // IsClosed M}), homogeneous M.val →
        ∀ J ⊆ M.val, homogeneous J → Experiment.valid (observationLaw A) T (κ n A T M) J
          (ENNReal.ofReal ((1+η)*√(2*L n)*designRadius A T M.val J 1))
          (ENNReal.ofReal (exp (-L n))) := by
  classical
  let δ (n : ℕ) := ENNReal.ofReal (exp (-L n))
  let t (n : ℕ) : ℝ := normCutoff (stdGaussian (G n)) (δ n)
  let ε (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by
    change 0 < ((_ + 1 : ℕ) : ℝ)
    positivity
  have he (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have htail (n : ℕ) : (stdGaussian (G n)) {g | t n < ‖g‖} ≤ δ n :=
    normCutoff_valid _ (ENNReal.ofReal_pos.mpr (exp_pos _))
  have hrule (n : ℕ) (A : G n →L[ℝ] O n) (T : O n →L[ℝ] E n)
      (M : {M : Set (O n) // IsClosed M}) :=
    simultaneous_relative_rule A T M.property (ht n).le (he n)
  choose κ hκ hcov hwidth using hrule
  refine ⟨κ, fun n A T M ↦ ⟨hκ n A T M, fun m hm ↦ (hcov n A T M m hm).trans (htail n)⟩, ?_⟩
  intro η hη hη'
  let a := η/8
  let s (n : ℕ) := √(2*L n)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a < 1 := by dsimp [a]; linarith
  have hs : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp (hL.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have hlarge := (hs.const_mul_atTop ha).eventually_ge_atTop 2
  have hLpos : ∀ᶠ n in atTop, 0 < L n := hL.eventually_gt_atTop 0
  have hεsmall : ∀ᶠ n in atTop, ε n < a :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds ha)
  filter_upwards [hLpos, hlarge, hεsmall,
    LowRankTails.rank_upper_eventually (fun n ↦ Module.finrank ℝ (G n)) L hLpos hrank ha]
    with n hn h2 hen hχ
  have hs0 : 0 ≤ s n := sqrt_nonneg _
  have htupper : t n ≤ (1+2*a)*s n := calc
    _ ≤ (1+a)*s n+2 := normCutoff_le _ (by positivity : 0 ≤ (1+a)*s n)
      (low_rank_norm_tail (G n) hn ha hχ)
    _ ≤ _ := by change 2 ≤ a * s n at h2; linarith
  have hc : (1+ε n)*t n ≤ (1+η)*s n := calc
    _ ≤ (1+a)*((1+2*a)*s n) :=
      mul_le_mul (by linarith) htupper (ht n).le (by linarith)
    _ = ((1+a)*(1+2*a))*s n := (mul_assoc _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hs0
      have hηa : 8*a = η := by dsimp [a]; ring
      nlinarith only [ha.le, hηa, mul_nonneg ha.le (sub_nonneg.mpr ha'.le)]
  intro A T M hhom J hJM hJ
  have hD : 0 ≤ designRadius A T M.val J 1 :=
    le_csInf ⟨_, anchor_cap A T M.val J zero_le_one⟩ fun r hr ↦ hr.1
  have hscale : designRadius A T M.val J (t n) = t n * designRadius A T M.val J 1 := by
    simpa only [mul_one] using designRadius_scale A T hhom hJ (t := 1) (ht n)
  have hcap : ENNReal.ofReal ((1+ε n)*designRadius A T M.val J (t n)) ≤
      ENNReal.ofReal ((1+η)*s n*designRadius A T M.val J 1) := by
    rw [hscale, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc hD)
  intro m hm
  exact (Experiment.valid_mono (hwidth n A T M J hJM) Subset.rfl hcap m hm).trans (htail n)

end ConfidenceBalls.LowDesign
