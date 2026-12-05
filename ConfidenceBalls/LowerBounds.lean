module

public import ConfidenceBalls.LowerGaussian
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Lower bounds from indistinguishable states, finite witnesses and reflection

A rule consists of a center and a reported radius on an observation space.
An independent random seed may be part of the observation. The common
reference measure used in a finite-witness bound need not be a model law.
-/

open Set MeasureTheory
open scoped ENNReal

namespace ConfidenceBalls.LowerBounds

variable {Ω ι : Type*} [MeasurableSpace Ω]

section Metric

variable {M : Type*} [PseudoMetricSpace M]

/-- Failure of closed-ball coverage at a specified target. -/
def miss (center : Ω → M) (radius : Ω → ℝ) (target : M) : Set Ω :=
  {ω | radius ω < dist (center ω) target}

/-- Failure of the radius cap. A report equal to the cap meets the guarantee. -/
def wide (radius : Ω → ℝ) (cap : ℝ) : Set Ω := {ω | cap < radius ω}

theorem measurable_miss [MeasurableSpace M] [OpensMeasurableSpace M]
    {center : Ω → M} {radius : Ω → ℝ} (hc : Measurable center)
    (hr : Measurable radius) (target : M) : MeasurableSet (miss center radius target) :=
  measurableSet_lt hr ((continuous_id.dist continuous_const).measurable.comp hc)

theorem measurable_wide {radius : Ω → ℝ} (hr : Measurable radius) (cap : ℝ) :
    MeasurableSet (wide radius cap) := measurableSet_lt measurable_const hr

/-- On one law, a small ball covering the nominal target must miss the other
target whenever their distance exceeds twice the cap. The nominal joint
failure is charged only once. -/
theorem two_targets_union (μ : Measure Ω) (center : Ω → M) (radius : Ω → ℝ)
    (a b : M) (cap : ℝ) (hsep : 2 * cap < dist a b) :
    μ univ ≤ μ (wide radius cap ∪ miss center radius a) + μ (miss center radius b) := by
  apply (measure_mono (t := (wide radius cap ∪ miss center radius a) ∪ miss center radius b)
    ?_).trans (measure_union_le _ _)
  intro ω _
  by_cases hw : cap < radius ω
  · exact Or.inl (Or.inl hw)
  by_cases ha : radius ω < dist (center ω) a
  · exact Or.inl (Or.inr ha)
  right
  change radius ω < dist (center ω) b
  have htri := dist_triangle a (center ω) b
  rw [dist_comm a (center ω)] at htri
  linarith

/-- Identical observational laws force a half-distance radius if the sum of
the nominal joint error and the alternative coverage error is below one. -/
theorem half_distance_of_same_law (nominal alternative : Measure Ω)
    [IsProbabilityMeasure nominal] (hlaw : alternative = nominal)
    (center : Ω → M) (radius : Ω → ℝ) (a b : M) (cap : ℝ)
    {δnom δalt : ℝ≥0∞}
    (hnom : nominal (wide radius cap ∪ miss center radius a) ≤ δnom)
    (halt : alternative (miss center radius b) ≤ δalt) (hbudget : δnom + δalt < 1) :
    dist a b / 2 ≤ cap := by
  rw [hlaw] at halt
  by_contra! h
  have hmass := (two_targets_union nominal center radius a b cap (by linarith)).trans
    (add_le_add hnom halt)
  rw [measure_univ] at hmass
  exact (not_lt_of_ge hmass) hbudget

/-- This version permits an arbitrary confidence set, including a whole-space
report. Only reports flagged as small must fit inside some ball at the cap.
The enclosing centers need no measurable selection. -/
theorem half_distance_of_confidence_set (μ : Measure Ω) [IsProbabilityMeasure μ]
    (report : Ω → Set M) (small : Set Ω) (a b : M) (cap : ℝ)
    (hfit : ∀ ω ∈ small, ∃ x : M, report ω ⊆ Metric.closedBall x cap)
    {δnom δalt : ℝ≥0∞}
    (hnom : μ {ω | ω ∉ small ∨ a ∉ report ω} ≤ δnom)
    (halt : μ {ω | b ∉ report ω} ≤ δalt) (hbudget : δnom + δalt < 1) :
    dist a b / 2 ≤ cap := by
  by_contra! h
  have hsub : univ ⊆ {ω | ω ∉ small ∨ a ∉ report ω} ∪ {ω | b ∉ report ω} := by
    intro ω _
    by_contra hω
    change ¬ ((ω ∉ small ∨ a ∉ report ω) ∨ b ∉ report ω) at hω
    simp only [not_or, not_not] at hω
    obtain ⟨x, hx⟩ := hfit ω hω.1.1
    have ha : dist a x ≤ cap := hx hω.1.2
    have hb : dist b x ≤ cap := hx hω.2
    have htri := dist_triangle a x b
    rw [dist_comm x b] at htri
    linarith
  have hm := (measure_mono (μ := μ) hsub).trans ((measure_union_le _ _).trans (add_le_add hnom halt))
  rw [measure_univ] at hm
  exact (not_lt_of_ge hm) hbudget

/-- Without a trusted anchor, two disjoint sets of `q` studies may both
explain the identical observed study means. If `2*q ≤ m`, honest uniform
joint control at any cap smaller than half an available target separation
is impossible. The law of the whole data set may depend on all study means. -/
theorem no_anchor_uniform_cap {m q : ℕ} (hcount : 2 * q ≤ m)
    (law : (Fin m → M) → Measure Ω) [∀ means, IsProbabilityMeasure (law means)]
    (center : Ω → M) (radius : Ω → ℝ) (cap : ℝ)
    (hfar : ∃ a b : M, 2 * cap < dist a b) {δ : ℝ≥0∞} (hbudget : δ + δ < 1) :
    ¬ ∀ (means : Fin m → M) (θ : M),
      (∃ G : Finset (Fin m), G.card = q ∧ ∀ i ∈ G, means i = θ) →
      law means (wide radius cap ∪ miss center radius θ) ≤ δ := by
  classical
  intro hsuccess
  have hq : q ≤ (Finset.univ : Finset (Fin m)).card := by simpa using (show q ≤ m by omega)
  obtain ⟨A, hA, hAcard⟩ := Finset.exists_subset_card_eq hq
  have hleft : q ≤ ((Finset.univ : Finset (Fin m)) \ A).card := by
    rw [Finset.card_sdiff_of_subset hA, Finset.card_univ, Fintype.card_fin, hAcard]
    omega
  obtain ⟨B, hB, hBcard⟩ := Finset.exists_subset_card_eq hleft
  obtain ⟨a, b, hab⟩ := hfar
  let means (i : Fin m) := if i ∈ A then a else b
  have hnom := hsuccess means a ⟨A, hAcard, fun i hi ↦ by simp [means, hi]⟩
  have halt := hsuccess means b ⟨B, hBcard, fun i hi ↦ by
    simp [means, (Finset.mem_sdiff.mp (hB hi)).2]⟩
  have hcap := half_distance_of_same_law (law means) (law means) rfl center radius a b cap hnom
    ((measure_mono subset_union_right).trans halt) hbudget
  linarith

/-- Pointwise geometric obstruction on a common observation region. This
bound also applies to an unnormalized reference measure on a local box. -/
theorem finite_witness_mass (μ : Measure Ω) (region : Set Ω) (I : Finset ι)
    (target : ι → M) (center : Ω → M) (radius : Ω → ℝ) (cap : ℝ)
    (hgeom : ¬ ∃ x : M, ∀ i ∈ I, dist x (target i) ≤ cap) :
    μ region ≤ μ (region ∩ wide radius cap) +
      ∑ i ∈ I, μ (region ∩ miss center radius (target i)) := by
  classical
  let bad (i : ι) := region ∩ miss center radius (target i)
  have hcover : region ⊆ (region ∩ wide radius cap) ∪ ⋃ i ∈ I, bad i := by
    intro ω hω
    by_cases hw : cap < radius ω
    · exact Or.inl ⟨hω, hw⟩
    have hex : ∃ i ∈ I, radius ω < dist (center ω) (target i) := by
      by_contra! hc
      exact hgeom ⟨center ω, fun i hi ↦ (hc i hi).trans (not_lt.mp hw)⟩
    obtain ⟨i, hi, hmiss⟩ := hex
    exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, hω, hmiss⟩)
  exact (measure_mono hcover).trans ((measure_union_le _ _).trans
    (add_le_add_right (measure_biUnion_finset_le I bad) _))

/-- Each selected state controls its own coverage event. A separate nominal
law controls width. Likelihood comparisons put these different guarantees
on the same observation region. -/
theorem finite_witness_testing [MeasurableSpace M] [OpensMeasurableSpace M]
    (reference nominal : Measure Ω) (state : ι → Measure Ω) (region : Set Ω)
    (I : Finset ι) (target : ι → M) {center : Ω → M} {radius : Ω → ℝ}
    (hc : Measurable center) (hr : Measurable radius) (cap : ℝ)
    (hgeom : ¬ ∃ x : M, ∀ i ∈ I, dist x (target i) ≤ cap)
    {δnom εnom : ℝ≥0∞} {δ ε : ι → ℝ≥0∞}
    (hwidth : nominal (wide radius cap) ≤ δnom)
    (hcoverage : ∀ i ∈ I, state i (miss center radius (target i)) ≤ δ i)
    (htnom : Transfer.SmallEventBound nominal reference region δnom εnom)
    (ht : ∀ i ∈ I, Transfer.SmallEventBound (state i) reference region (δ i) (ε i)) :
    reference region ≤ εnom + ∑ i ∈ I, ε i := by
  apply (finite_witness_mass reference region I target center radius cap hgeom).trans
  exact add_le_add (htnom _ (measurable_wide hr cap) hwidth)
    (Finset.sum_le_sum fun i hi ↦
      ht i hi _ (measurable_miss hc hr _) (hcoverage i hi))

end Metric

section Helly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Even an infinite target family that cannot fit in a cap has a certificate
of at most `dim E + 1` targets: intersect the compact convex sets of centers. -/
theorem helly_ball_witness (target : ι → E) (cap : ℝ)
    (hgeom : ¬ ∃ x : E, ∀ i, dist x (target i) ≤ cap) :
    ∃ I : Finset ι, I.card ≤ Module.finrank ℝ E + 1 ∧
      ¬ ∃ x : E, ∀ i ∈ I, dist x (target i) ≤ cap := by
  classical
  by_contra! hsmall
  apply hgeom
  obtain ⟨x, hx⟩ := Convex.helly_theorem_compact' (𝕜 := ℝ)
    (F := fun i ↦ Metric.closedBall (target i) cap)
    (fun i ↦ convex_closedBall (target i) cap)
    (fun i ↦ isCompact_closedBall (target i) cap) (by
      intro I hI
      obtain ⟨x, hx⟩ := hsmall I hI
      exact ⟨x, mem_iInter₂.mpr fun i hi ↦ hx i hi⟩)
  exact ⟨x, fun i ↦ mem_iInter.mp hx i⟩

/-- The number of likelihood comparisons depends on the target dimension,
including one more comparison for nominal width. The index set may be
infinite. In the paper's noise-support coordinates this dimension is the
rank of the trusted marginal. -/
theorem helly_testing_budget [MeasurableSpace E] [OpensMeasurableSpace E]
    (reference nominal : Measure Ω) (state : ι → Measure Ω) (region : Set Ω)
    (target : ι → E) {center : Ω → E} {radius : Ω → ℝ}
    (hc : Measurable center) (hr : Measurable radius) (cap : ℝ)
    (hgeom : ¬ ∃ x : E, ∀ i, dist x (target i) ≤ cap)
    {δnom εnom δ ε : ℝ≥0∞} (hwidth : nominal (wide radius cap) ≤ δnom)
    (hcoverage : ∀ i, state i (miss center radius (target i)) ≤ δ)
    (htnom : Transfer.SmallEventBound nominal reference region δnom εnom)
    (ht : ∀ i, Transfer.SmallEventBound (state i) reference region δ ε) :
    reference region ≤ εnom + (Module.finrank ℝ E + 1 : ℕ) * ε := by
  obtain ⟨I, hcard, hI⟩ := helly_ball_witness target cap hgeom
  have h := finite_witness_testing reference nominal state region I target hc hr cap hI
    (δ := fun _ ↦ δ) (ε := fun _ ↦ ε) hwidth (fun i _ ↦ hcoverage i) htnom
    (fun i _ ↦ ht i)
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  exact h.trans (add_le_add_right (mul_le_mul_left (Nat.cast_le.mpr hcard) _) _)

end Helly

/-- For targets in a translate of a finite-dimensional noise subspace, a
certificate uses the subspace dimension even when a rule reports arbitrary
ambient centers. Orthogonal projection is contractive toward every target. -/
theorem affine_helly_ball_witness {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : Submodule ℝ V) [FiniteDimensional ℝ S] (a : V) (target : ι → S) (cap : ℝ)
    (hgeom : ¬ ∃ x : V, ∀ i, dist x (a + (target i : V)) ≤ cap) :
    ∃ I : Finset ι, I.card ≤ Module.finrank ℝ S + 1 ∧
      ¬ ∃ x : V, ∀ i ∈ I, dist x (a + (target i : V)) ≤ cap := by
  have hsub : ¬ ∃ x : S, ∀ i, dist x (target i) ≤ cap := by
    rintro ⟨x, hx⟩
    refine hgeom ⟨a + x, fun i ↦ ?_⟩
    simpa only [dist_add_left] using! hx i
  obtain ⟨I, hcard, hI⟩ := helly_ball_witness target cap hsub
  refine ⟨I, hcard, ?_⟩
  rintro ⟨x, hx⟩
  refine hI ⟨S.orthogonalProjectionOnto (x - a), fun i hi ↦ ?_⟩
  calc
    _ ≤ dist (x - a) (target i : V) := by
      simpa using S.lipschitzWith_orthogonalProjectionOnto.dist_le_mul (x - a) (target i : V)
    _ = dist x (a + (target i : V)) := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    _ ≤ cap := hx i hi

section Reflection

/-- Reflection forces an actual error on at least one of two equally
distributed observations. No independence of the errors is required. -/
theorem reflection_mass (μ : Measure Ω) {reflect : Ω → Ω}
    (hsym : MeasurePreserving reflect μ μ) {region error : Set Ω}
    (herror : MeasurableSet error)
    (hpair : ∀ ω ∈ region, ω ∈ error ∨ reflect ω ∈ error) :
    μ region ≤ 2 * μ error := by
  calc
    _ ≤ μ (error ∪ reflect ⁻¹' error) := measure_mono hpair
    _ ≤ μ error + μ (reflect ⁻¹' error) := measure_union_le _ _
    _ = _ := by rw [hsym.measure_preimage herror.nullMeasurableSet, two_mul]

/-- Paired losses `‖v+w‖` and `‖v-w‖` cannot both lie below `‖v‖`. -/
theorem reflected_norm_miss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v w : E) (r : ℝ) (h : r < ‖v‖) : r < ‖v + w‖ ∨ r < ‖v - w‖ := by
  have htri : 2 * ‖v‖ ≤ ‖v + w‖ + ‖v - w‖ := calc
    2 * ‖v‖ = ‖(2 : ℝ) • v‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    _ = ‖(v + w) + (v - w)‖ := by rw [two_smul]; congr 1; abel
    _ ≤ _ := norm_add_le _ _
  by_contra! hmiss
  linarith

/-- On a small-report event invariant under reflection, projected losses
above the cap force at least half the mass into actual misses. -/
theorem reflected_small_reports {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) {reflect : Ω → Ω} (hsym : MeasurePreserving reflect μ μ)
    (v w : Ω → E) (r : Ω → ℝ) (small : Set Ω)
    (hmiss : MeasurableSet (small ∩ {ω | r ω < ‖v ω + w ω‖}))
    (hsmall : ∀ ω ∈ small, reflect ω ∈ small)
    (hv : ∀ ω ∈ small, v (reflect ω) = v ω)
    (hw : ∀ ω ∈ small, w (reflect ω) = -w ω)
    (hr : ∀ ω ∈ small, r (reflect ω) = r ω) :
    μ (small ∩ {ω | r ω < ‖v ω‖}) ≤ 2 * μ (small ∩ {ω | r ω < ‖v ω + w ω‖}) := by
  apply reflection_mass μ hsym hmiss
  intro ω hω
  obtain h | h := reflected_norm_miss (v ω) (w ω) (r ω) hω.2
  · exact Or.inl ⟨hω.1, h⟩
  · refine Or.inr ⟨hsmall ω hω.1, ?_⟩
    change r (reflect ω) < ‖v (reflect ω) + w (reflect ω)‖
    simpa only [hv ω hω.1, hw ω hω.1, hr ω hω.1, ← sub_eq_add_neg] using! h

end Reflection

end ConfidenceBalls.LowerBounds
