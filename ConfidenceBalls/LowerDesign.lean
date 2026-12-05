module

public import ConfidenceBalls.LowerFiber
public import ConfidenceBalls.Experiment
public import Mathlib.Basic.Real.Pointwise

@[expose] public section

/-!
# Low-dimensional confidence balls with a possibly singular design

`A` is a linear noise factor and `T` extracts the target from a study mean.
Compatibility is defined by a preimage in the noise ball, so no inverse
covariance is needed. A countable dense grid gives one measurable procedure
for all nominal faces. Its input for measurability is the Borel measurability
of each fixed grid point's worst distance to the feasible targets.
-/

open Set MeasureTheory ProbabilityTheory
open scoped Pointwise ENNReal ProbabilityTheory

namespace ConfidenceBalls.LowDesign

section Geometry

variable {G O E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup O] [NormedSpace ℝ O] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a singular experiment only translates of the range of the noise
factor are possible. -/
def compatible (A : G →L[ℝ] O) (t : ℝ) (z m : O) : Prop :=
  ∃ g : G, ‖g‖ ≤ t ∧ m + A g = z

/-- A mean class is stable under every positive scalar. This includes unions
of linear reliability faces. -/
def homogeneous (M : Set O) : Prop := ∀ s : ℝ, 0 < s → ∀ m ∈ M, s • m ∈ M

theorem compatible_scale {A : G →L[ℝ] O} {s : ℝ} (hs : 0 < s) {t : ℝ} {z m : O} :
    compatible A (s * t) (s • z) (s • m) ↔ compatible A t z m := by
  constructor
  · rintro ⟨g, hg, he⟩
    refine ⟨s⁻¹ • g, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), ← div_eq_inv_mul]
      exact (div_le_iff₀ hs).mpr (by simpa only [mul_comm] using hg)
    · have h := congrArg (fun x : O ↦ s⁻¹ • x) he
      simpa only [smul_add, inv_smul_smul₀ hs.ne', map_smul] using h
  · rintro ⟨g, hg, rfl⟩
    exact ⟨s • g, by simpa only [norm_smul, Real.norm_of_nonneg hs.le] using
      mul_le_mul_of_nonneg_left hg hs.le, by rw [map_smul, smul_add]⟩

/-- Geometrically possible caps at noise radius `t`. A separate center may
be chosen at each compatible observation. -/
def caps (A : G →L[ℝ] O) (T : O →L[ℝ] E) (M J : Set O) (t : ℝ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∀ z, (∃ m ∈ J, compatible A t z m) →
    ∃ c : E, ∀ m ∈ M, compatible A t z m → dist c (T m) ≤ r}

/-- The infimum of all uniform enclosing caps. -/
noncomputable def designRadius (A : G →L[ℝ] O) (T : O →L[ℝ] E)
    (M J : Set O) (t : ℝ) : ℝ := sInf (caps A T M J t)

theorem caps_scale_forward (A : G →L[ℝ] O) (T : O →L[ℝ] E) {M J : Set O}
    (hM : homogeneous M) (hJ : homogeneous J) {s t r : ℝ} (hs : 0 < s)
    (hr : r ∈ caps A T M J t) : s * r ∈ caps A T M J (s * t) := by
  refine ⟨mul_nonneg hs.le hr.1, ?_⟩
  rintro z ⟨m, hm, hfit⟩
  have undo (m : O) (hg : compatible A (s*t) z m) :
      compatible A t (s⁻¹ • z) (s⁻¹ • m) := by
    apply (compatible_scale hs).mp
    simpa only [smul_inv_smul₀ hs.ne'] using hg
  obtain ⟨c, hc⟩ := hr.2 (s⁻¹ • z) ⟨s⁻¹ • m, hJ _ (inv_pos.mpr hs) _ hm, undo _ hfit⟩
  refine ⟨s • c, fun m hm hfit ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_left
    (hc (s⁻¹ • m) (hM _ (inv_pos.mpr hs) _ hm) (undo _ hfit)) hs.le
  rw [← Real.norm_of_nonneg hs.le, ← dist_smul₀] at h
  simpa only [map_smul, smul_inv_smul₀ hs.ne', Real.norm_of_nonneg hs.le] using h

theorem caps_scale (A : G →L[ℝ] O) (T : O →L[ℝ] E) {M J : Set O}
    (hM : homogeneous M) (hJ : homogeneous J) {s t : ℝ} (hs : 0 < s) :
    caps A T M J (s*t) = s • caps A T M J t := by
  ext r
  constructor
  · intro hr
    have h := caps_scale_forward A T hM hJ (inv_pos.mpr hs) hr
    exact ⟨s⁻¹ * r, by simpa only [inv_mul_cancel_left₀ hs.ne'] using h,
      by simp [smul_eq_mul, hs.ne']⟩
  · rintro ⟨v, hv, rfl⟩
    exact caps_scale_forward A T hM hJ hs hv

theorem designRadius_scale (A : G →L[ℝ] O) (T : O →L[ℝ] E) {M J : Set O}
    (hM : homogeneous M) (hJ : homogeneous J) {s t : ℝ} (hs : 0 < s) :
    designRadius A T M J (s*t) = s * designRadius A T M J t := by
  rw [designRadius, caps_scale A T hM hJ hs, Real.sInf_smul_of_nonneg hs.le]
  rfl

/-- Scaling the noise factor is exactly scaling the latent ball. In
particular `s = 1 / sqrt n` puts the noise-unit result in sample units. -/
theorem compatible_smul_noise (A : G →L[ℝ] O) {s : ℝ} (hs : 0 < s) {t : ℝ} {z m : O} :
    compatible (s • A) t z m ↔ compatible A (s * t) z m := by
  constructor
  · rintro ⟨g, hg, he⟩
    exact ⟨s • g, by simpa only [norm_smul, Real.norm_of_nonneg hs.le] using
      mul_le_mul_of_nonneg_left hg hs.le, by simpa only [map_smul] using! he⟩
  · rintro ⟨g, hg, he⟩
    refine ⟨s⁻¹ • g, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), ← div_eq_inv_mul]
      exact (div_le_iff₀ hs).mpr (by simpa only [mul_comm] using hg)
    · change m + s • A (s⁻¹ • g) = z
      rw [map_smul, smul_inv_smul₀ hs.ne']
      exact he

theorem designRadius_noise_scale (A : G →L[ℝ] O) (T : O →L[ℝ] E) {M J : Set O}
    (hM : homogeneous M) (hJ : homogeneous J) {s t : ℝ} (hs : 0 < s) :
    designRadius (s • A) T M J t = s * designRadius A T M J t := by
  have hcaps : caps (s • A) T M J t = caps A T M J (s * t) := by
    ext r
    simp only [caps, mem_ofPred_eq, compatible_smul_noise A hs]
  calc
    _ = designRadius A T M J (s * t) := congrArg sInf hcaps
    _ = _ := designRadius_scale A T hM hJ hs

/-- Every feasible target is within the bounded trusted projection of the
noise ball about the observed target. -/
theorem anchor_bound (A : G →L[ℝ] O) (T : O →L[ℝ] E) {t : ℝ} {z m : O}
    (h : compatible A t z m) : dist (T z) (T m) ≤ ‖T.comp A‖ * t := by
  obtain ⟨g, hg, rfl⟩ := h
  calc
    dist (T (m + A g)) (T m) = ‖(T.comp A) g‖ := by simp [dist_eq_norm]
    _ ≤ ‖T.comp A‖ * ‖g‖ := (T.comp A).le_opNorm g
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (norm_nonneg _)

theorem anchor_cap (A : G →L[ℝ] O) (T : O →L[ℝ] E) (M J : Set O) {t : ℝ} (ht : 0 ≤ t) :
    ‖T.comp A‖ * t ∈ caps A T M J t :=
  ⟨mul_nonneg (norm_nonneg _) ht, fun z _ ↦ ⟨T z, fun _ _ h ↦ anchor_bound A T h⟩⟩

/-- Candidate caps around the full set of possible targets at one observation. -/
def pointCaps (A : G →L[ℝ] O) (T : O →L[ℝ] E) (M : Set O) (t : ℝ) (z : O) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ c : E, ∀ m ∈ M, compatible A t z m → dist c (T m) ≤ r}

/-- The range of local enclosing radii on the nominal neighborhood, adjoining
zero so the empty nominal family has value zero. -/
def localRadii (A : G →L[ℝ] O) (T : O →L[ℝ] E) (M J : Set O) (t : ℝ) : Set ℝ :=
  {v | v = 0 ∨ ∃ z, (∃ m ∈ J, compatible A t z m) ∧ v = sInf (pointCaps A T M t z)}

/-- The uniform-cap definition agrees with the paper's supremum of the
pointwise enclosing radii. Interchanging the supremum and infimum here
does not presuppose one center for different observations. -/
theorem designRadius_eq_sup_local (A : G →L[ℝ] O) (T : O →L[ℝ] E) (M J : Set O)
    {t : ℝ} (ht : 0 ≤ t) : designRadius A T M J t = sSup (localRadii A T M J t) := by
  let bound := ‖T.comp A‖ * t
  have hbound : bound ∈ caps A T M J t := anchor_cap A T M J ht
  have hpoint (z : O) : bound ∈ pointCaps A T M t z :=
    ⟨hbound.1, T z, fun _ _ h ↦ anchor_bound _ _ h⟩
  have hpointB (z : O) : BddBelow (pointCaps A T M t z) := ⟨0, fun _ h ↦ h.1⟩
  have hlocal_nonempty : (localRadii A T M J t).Nonempty := ⟨0, Or.inl rfl⟩
  have hlocalB : BddAbove (localRadii A T M J t) := by
    refine ⟨bound, ?_⟩
    rintro v (rfl | ⟨z, _, rfl⟩)
    · exact hbound.1
    · exact csInf_le (hpointB _) (hpoint _)
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    apply csInf_le (s := caps A T M J t) ⟨0, fun _ h ↦ h.1⟩
    refine ⟨(le_csSup hlocalB (Or.inl rfl)).trans hr.le, ?_⟩
    intro z hz
    have hloc : sInf (pointCaps A T M t z) ≤ sSup (localRadii A T M J t) :=
      le_csSup hlocalB (Or.inr ⟨z, hz, rfl⟩)
    obtain ⟨v, hv, hvr⟩ := exists_lt_of_csInf_lt ⟨bound, hpoint z⟩ (hloc.trans_lt hr)
    obtain ⟨c, hc⟩ := hv.2
    exact ⟨c, fun m hm hfit ↦ (hc m hm hfit).trans hvr.le⟩
  · apply le_csInf ⟨bound, hbound⟩
    intro r hr
    apply csSup_le hlocal_nonempty
    rintro v (rfl | ⟨z, hz, rfl⟩)
    · exact hr.1
    · exact csInf_le (hpointB z) ⟨hr.1, hr.2 z hz⟩

/-- Include zero when the compatible set is empty. -/
def distances (A : G →L[ℝ] O) (T : O →L[ℝ] E) (M : Set O) (t : ℝ) (z : O) (c : E) : Set ℝ :=
  {d | d = 0 ∨ ∃ m ∈ M, compatible A t z m ∧ d = dist c (T m)}

/-- The exact radius needed by a specified center at a specified observation. -/
noncomputable def extent (A : G →L[ℝ] O) (T : O →L[ℝ] E) (M : Set O) (t : ℝ)
    (z : O) (c : E) : ℝ := sSup (distances A T M t z c)

private theorem distances_bounded (A : G →L[ℝ] O) (T : O →L[ℝ] E) (M : Set O)
    {t : ℝ} (ht : 0 ≤ t) (z : O) (c : E) : BddAbove (distances A T M t z c) := by
  refine ⟨dist c (T z) + ‖T.comp A‖ * t, ?_⟩
  rintro d (rfl | ⟨m, _, hm, rfl⟩)
  · positivity
  · exact (dist_triangle c (T z) (T m)).trans (add_le_add_right (anchor_bound A T hm) _)

theorem extent_nonneg (A : G →L[ℝ] O) (T : O →L[ℝ] E) (M : Set O) {t : ℝ}
    (ht : 0 ≤ t) (z : O) (c : E) : 0 ≤ extent A T M t z c :=
  le_csSup (distances_bounded A T M ht z c) (Or.inl rfl)

theorem extent_covers (A : G →L[ℝ] O) (T : O →L[ℝ] E) {M : Set O} {t : ℝ}
    (ht : 0 ≤ t) {z m : O} (c : E) (hm : m ∈ M) (hf : compatible A t z m) :
    dist c (T m) ≤ extent A T M t z c :=
  le_csSup (distances_bounded A T M ht z c) (Or.inr ⟨m, hm, hf, rfl⟩)

theorem extent_le_of_enclosing (A : G →L[ℝ] O) (T : O →L[ℝ] E) {M : Set O} {t r : ℝ}
    {z : O} {c : E} (hr : 0 ≤ r) (hc : ∀ m ∈ M, compatible A t z m → dist c (T m) ≤ r)
    (v : E) : extent A T M t z v ≤ dist v c + r := by
  apply csSup_le ⟨0, Or.inl rfl⟩
  rintro d (rfl | ⟨m, hm, hfit, rfl⟩)
  · positivity
  · exact (dist_triangle v c (T m)).trans (add_le_add_right (hc m hm hfit) _)

end Geometry

section Gaussian

variable {G O E : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup O] [NormedSpace ℝ O] [MeasurableSpace O] [BorelSpace O]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One whitened Gaussian vector is sent through the given noise factor.
The map permits both singular observational covariance and rank zero. -/
noncomputable def observationLaw (A : G →L[ℝ] O) (m : O) : Measure O :=
  (stdGaussian G).map fun g ↦ m + A g

instance (A : G →L[ℝ] O) (m : O) : IsProbabilityMeasure (observationLaw A m) where
  measure_univ := by
    rw [observationLaw, Measure.map_apply (show Measurable (fun g : G ↦ m + A g) by fun_prop)
      MeasurableSet.univ, preimage_univ, measure_univ]

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace E] [BorelSpace E] in
/-- In particular, a finite union of closed reliability faces has measurable
extents. Project a closed set along the compact latent noise ball, then
recover strict superlevel sets with countably many rational thresholds. -/
theorem measurable_extent_closed (A : G →L[ℝ] O) (T : O →L[ℝ] E) {M : Set O}
    (hM : IsClosed M) {t : ℝ} (ht : 0 ≤ t) (c : E) :
    Measurable fun z ↦ extent A T M t z c := by
  let B := Metric.closedBall (0 : G) t
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F (q : ℚ) : Set (O × B) := {p | p.1 - A p.2 ∈ M ∧ (q : ℝ) ≤ dist c (T (p.1 - A p.2))}
  have hclosed (q : ℚ) : IsClosed (F q) :=
    (hM.preimage (show Continuous (fun p : O × B ↦ p.1 - A p.2) by fun_prop)).inter
      (isClosed_le continuous_const (show Continuous (fun p : O × B ↦ dist c (T (p.1 - A p.2)))
        by fun_prop))
  apply measurable_of_Ioi
  intro r
  by_cases hr : r < 0
  · have hset : (fun z ↦ extent A T M t z c) ⁻¹' Ioi r = univ :=
      eq_univ_of_forall fun z ↦ hr.trans_le (extent_nonneg A T M ht z c)
    rw [hset]
    exact MeasurableSet.univ
  have hset : (fun z ↦ extent A T M t z c) ⁻¹' Ioi r =
      ⋃ q : {q : ℚ // r < (q : ℝ)}, Prod.fst '' (F q) := by
    ext z
    constructor
    · intro hz
      obtain ⟨d, hd, hrd⟩ := exists_lt_of_lt_csSup
        (s := distances A T M t z c) ⟨0, Or.inl rfl⟩ hz
      rcases hd with rfl | ⟨m, hm, ⟨g, hg, he⟩, rfl⟩
      · exact (hr hrd).elim
      obtain ⟨q, hq, hqd⟩ := exists_rat_btwn hrd
      have hzg : z - A g = m := by rw [← he]; abel
      have hgb : g ∈ B := by simpa [B, Metric.mem_closedBall] using hg
      refine mem_iUnion.mpr ⟨⟨q, hq⟩, (z, ⟨g, hgb⟩), ?_, rfl⟩
      change z - A g ∈ M ∧ (q : ℝ) ≤ dist c (T (z - A g))
      rw [hzg]
      exact ⟨hm, hqd.le⟩
    · intro hz
      obtain ⟨q, ⟨⟨y, g⟩, hp, rfl⟩⟩ := mem_iUnion.mp hz
      have hball : dist (g : G) 0 ≤ t := g.property
      have hg : ‖(g : G)‖ ≤ t := by simpa only [dist_zero_right] using hball
      have hc := extent_covers A T ht (z := y) (m := y - A g) c hp.1
        ⟨g, hg, sub_add_cancel _ _⟩
      exact q.property.trans_le (hp.2.trans hc)
  rw [hset]
  exact MeasurableSet.iUnion fun q ↦ (isClosedMap_fst_of_compactSpace _ (hclosed q)).measurableSet

/-- A single measurable rule encloses all compatible targets. Every nominal
face gets its own cap. The only regularity of the model used by the selector is
the measurability of the actual extents at countably many fixed centers. -/
theorem simultaneous_enclosing_rule (A : G →L[ℝ] O) (T : O →L[ℝ] E) (M : Set O)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) (grid : ℕ → E)
    (hdense : ∀ c : E, ∃ k, dist (grid k) c < ε)
    (hmeas : ∀ k, Measurable fun z ↦ extent A T M t z (grid k)) :
    ∃ κ : Experiment.Rule O E, IsMarkovKernel κ ∧
      Experiment.valid (observationLaw A) T κ M ⊤ ((stdGaussian G) {g | t < ‖g‖}) ∧
      ∀ J ⊆ M, ∀ r ∈ caps A T M J t, Experiment.valid (observationLaw A) T κ J
        (ENNReal.ofReal (r + 2 * ε)) ((stdGaussian G) {g | t < ‖g‖}) := by
  classical
  let f (k : ℕ) (z : O) := extent A T M t z (grid k)
  let best (z : O) := ⨅ k, f k z
  have hbest : Measurable best := Measurable.iInf hmeas
  have hfind (z : O) : ∃ k, f k z < best z + ε :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε)
  have hset (k : ℕ) : MeasurableSet {z | f k z < best z + ε} :=
    measurableSet_lt (hmeas k) (hbest.add_const ε)
  let idx z := Nat.find (hfind z)
  let center z := grid (idx z)
  let radius z := f (idx z) z
  have hidx : Measurable idx := measurable_find hfind hset
  have hcenter : Measurable center := (measurable_of_countable grid).comp hidx
  have hradius : Measurable radius := Measurable.find hmeas hset hfind
  have hnear (z : O) : radius z < best z + ε := Nat.find_spec (hfind z)
  have hbound (J : Set O) (r : ℝ) (hr : r ∈ caps A T M J t) (z : O)
      (hz : ∃ m ∈ J, compatible A t z m) : radius z ≤ r + 2 * ε := by
    obtain ⟨c, hc⟩ := hr.2 z hz
    obtain ⟨k, hk⟩ := hdense c
    have hb : best z ≤ f k z := ciInf_le ⟨0, by
      rintro _ ⟨j, rfl⟩; exact extent_nonneg A T M ht z (grid j)⟩ k
    have he := extent_le_of_enclosing A T hr.1 hc (grid k)
    change f k z ≤ _ at he
    linarith [hnear z]
  let report z := (center z, ENNReal.ofReal (radius z))
  have hreport : Measurable report := hcenter.prodMk hradius.ennreal_ofReal
  let κ := Kernel.deterministic report hreport
  refine ⟨κ, inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _)), ?_, ?_⟩
  · intro m hm
    rw [Measure.deterministic_comp_eq_map, observationLaw,
      Measure.map_apply hreport (Experiment.measurable_failure _ _),
      Measure.map_apply (show Measurable (fun g : G ↦ m + A g) by fun_prop)
        (hreport (Experiment.measurable_failure _ _))]
    apply measure_mono
    intro g hg
    change t < ‖g‖
    by_contra! h
    have hf : compatible A t (m + A g) m := ⟨g, h, rfl⟩
    have hc := extent_covers A T ht (center (m + A g)) hm hf
    have he : edist (center (m + A g)) (T m) ≤ ENNReal.ofReal (radius (m + A g)) := by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hc
    exact hg.elim he.not_gt (not_lt_of_ge le_top)
  · intro J hJ r hr m hm
    rw [Measure.deterministic_comp_eq_map, observationLaw,
      Measure.map_apply hreport (Experiment.measurable_failure _ _),
      Measure.map_apply (show Measurable (fun g : G ↦ m + A g) by fun_prop)
        (hreport (Experiment.measurable_failure _ _))]
    apply measure_mono
    intro g hg
    change t < ‖g‖
    by_contra! h
    have hf : compatible A t (m + A g) m := ⟨g, h, rfl⟩
    have hc := extent_covers A T ht (center (m + A g)) (hJ hm) hf
    have he : edist (center (m + A g)) (T m) ≤ ENNReal.ofReal (radius (m + A g)) := by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hc
    have hw := ENNReal.ofReal_le_ofReal (hbound J r hr _ ⟨m, hm, hf⟩)
    exact hg.elim he.not_gt hw.not_gt

/-- Taking the infimum over procedures removes the grid tolerance. Closed
faces and a separable target give the upper bound without assuming a
measurable minimizing center. -/
theorem radius_upper [TopologicalSpace.SeparableSpace E]
    (A : G →L[ℝ] O) (T : O →L[ℝ] E) {M J : Set O} (hM : IsClosed M) (hJ : J ⊆ M)
    {t : ℝ} (ht : 0 ≤ t) (δ : ℝ≥0∞) (hcal : (stdGaussian G) {g | t < ‖g‖} ≤ δ) :
    Experiment.radius (observationLaw A) T M J δ ≤ ENNReal.ofReal (designRadius A T M J t) := by
  have hne : (caps A T M J t).Nonempty := ⟨_, anchor_cap A T M J ht⟩
  have hD : 0 ≤ designRadius A T M J t := le_csInf hne fun _ hr ↦ hr.1
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hεr : 0 < (ε : ℝ) := hε
  have htol : 0 < (ε : ℝ) / 8 := by positivity
  let grid := TopologicalSpace.denseSeq E
  have hdense (c : E) : ∃ k, dist (grid k) c < (ε : ℝ) / 8 := by
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp
      (TopologicalSpace.denseRange_denseSeq E) c _ htol
    exact ⟨k, by simpa only [dist_comm] using hk⟩
  obtain ⟨κ, hκ, hcov, hwidth⟩ := simultaneous_enclosing_rule A T M ht htol grid hdense
    (fun k ↦ measurable_extent_closed A T hM ht (grid k))
  obtain ⟨r, hr, hnear⟩ := exists_lt_of_csInf_lt hne (show
    designRadius A T M J t < designRadius A T M J t + ε / 2 by linarith)
  have hle : Experiment.radius (observationLaw A) T M J δ ≤ ENNReal.ofReal (r + 2 * (ε / 8)) :=
    sInf_le ⟨κ, hκ, fun m hm ↦ (hcov m hm).trans hcal,
      fun m hm ↦ (hwidth J hJ r hr m hm).trans hcal⟩
  apply hle.trans
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hD ε.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The two Gaussian means may live on a proper affine support. A reporting
kernel observes only `m+A g`. Every compatible displacement is controlled
by its whitened length, even after arbitrary randomized decisions. -/
theorem comparison_at_compatible {D : Type*} [MeasurableSpace D]
    (A : G →L[ℝ] O) (κ : Kernel O D) [IsMarkovKernel κ] {z m : O} {t : ℝ}
    (hfit : compatible A t z m) (q : ℝ) :
    Transfer.SmallEventBound (κ ∘ₘ observationLaw A m) (κ ∘ₘ observationLaw A z) univ
      (LowerBounds.standardNormalCDF q) (LowerBounds.standardNormalCDF (q + t)) := by
  obtain ⟨g, hg, rfl⟩ := hfit
  let obs (x : G) := m + A g + A x
  have hobs : Measurable obs := by dsimp [obs]; fun_prop
  have h := LowerBounds.gaussian_vector_kernel (κ ∘ₖ Kernel.deterministic obs hobs) (-g) q
  have hstate : ((stdGaussian G).map (-g + ·)).map obs = observationLaw A m := by
    rw [Measure.map_map hobs (by fun_prop), observationLaw]
    congr 1
    funext x
    simp [obs, add_assoc]
  simp only [← Measure.comp_assoc, Measure.deterministic_comp_eq_map, hstate, norm_neg] at h
  intro F hF hs
  exact (h F hF hs).trans (measure_mono (Iic_subset_Iic.mpr (by linarith)))

end Gaussian

section Converse

variable {G O E : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup O] [NormedSpace ℝ O] [MeasurableSpace O] [BorelSpace O]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every feasible randomized statistical cap is also a geometric cap at
noise radius `t` whenever the Gaussian testing budget fits. Only the rank
of the target noise factor enters the count, even for an infinite family
of possible states and whole-space reports. -/
theorem cap_of_gaussian_testing (A : G →L[ℝ] O) (T : O →L[ℝ] E) (M J : Set O)
    {q t r : ℝ} (hr : 0 ≤ r) {δ : ℝ≥0∞} (hδ : δ ≤ LowerBounds.standardNormalCDF q)
    (hbudget : (Module.finrank ℝ (T.comp A).toLinearMap.range + 2 : ℕ) *
      LowerBounds.standardNormalCDF (q + t) < 1)
    (hstat : Experiment.feasible (observationLaw A) T M J (ENNReal.ofReal r) δ) :
    r ∈ caps A T M J t := by
  classical
  obtain ⟨κ, hκ, hcoverage, hwidth⟩ := hstat
  have : IsMarkovKernel κ := hκ
  refine ⟨hr, ?_⟩
  rintro z ⟨m₀, hm₀, hfit₀⟩
  by_contra hnone
  let F := {m : O // m ∈ M ∧ compatible A t z m}
  let S := (T.comp A).toLinearMap.range
  have hmem (i : F) : T i.val - T z ∈ S := by
    obtain ⟨g, _, he⟩ := i.property.2
    refine ⟨-g, ?_⟩
    change T (A (-g)) = _
    have heT : T i.val + T (A g) = T z := by simpa only [map_add] using congrArg T he
    rw [← heT, map_neg, map_neg]
    abel
  let y (i : F) : S := ⟨T i.val - T z, hmem i⟩
  have hrep (i : F) : T z + (y i : E) = T i.val := by dsimp [y]; abel
  have hnofit : ¬ ∃ x : E, ∀ i : F, dist x (T z + (y i : E)) ≤ r := by
    rintro ⟨x, hx⟩
    apply hnone
    refine ⟨x, fun m hm hfit ↦ ?_⟩
    simpa only [hrep] using hx ⟨m, hm, hfit⟩
  obtain ⟨I, hcard, hgeom⟩ := LowerBounds.affine_helly_ball_witness S (T z) y r hnofit
  let Q := κ ∘ₘ observationLaw A z
  let nominal := Experiment.failure (T m₀) (ENNReal.ofReal r)
  let miss (i : F) := Experiment.failure (T i.val) ⊤
  let ε := LowerBounds.standardNormalCDF (q + t)
  have hQnom : Q nominal ≤ ε := by
    have h := comparison_at_compatible A κ hfit₀ q nominal (Experiment.measurable_failure _ _)
      ((hwidth m₀ hm₀).trans hδ)
    simpa only [univ_inter] using h
  have hQalt (i : F) : Q (miss i) ≤ ε := by
    have h := comparison_at_compatible A κ i.property.2 q (miss i) (Experiment.measurable_failure _ _)
      ((hcoverage i.val i.property.1).trans hδ)
    simpa only [univ_inter] using h
  have hsub : univ ⊆ nominal ∪ ⋃ i ∈ I, miss i := by
    intro p _
    by_contra h
    have hw : p.2 ≤ ENNReal.ofReal r := le_of_not_gt (fun hl ↦ h (Or.inl (Or.inr hl)))
    apply hgeom
    refine ⟨p.1, fun i hi ↦ ?_⟩
    have hcov : edist p.1 (T i.val) ≤ p.2 := le_of_not_gt
      (fun hl ↦ h (Or.inr (mem_iUnion₂.mpr ⟨i, hi, Or.inl hl⟩)))
    rw [hrep, ← ENNReal.ofReal_le_ofReal_iff hr, ← edist_dist]
    exact hcov.trans hw
  have hmass : (1 : ℝ≥0∞) ≤ ε + ∑ _i ∈ I, ε := calc
    _ = Q univ := (measure_univ (μ := Q)).symm
    _ ≤ Q (nominal ∪ ⋃ i ∈ I, miss i) := measure_mono hsub
    _ ≤ Q nominal + ∑ i ∈ I, Q (miss i) :=
      (measure_union_le _ _).trans (add_le_add_right (measure_biUnion_finset_le I miss) _)
    _ ≤ _ := add_le_add hQnom (Finset.sum_le_sum fun i _ ↦ hQalt i)
  have hcount : ((I.card + 1 : ℕ) : ℝ≥0∞) ≤ (Module.finrank ℝ S + 2 : ℕ) :=
    Nat.cast_le.mpr (by omega)
  have hmass' : (1 : ℝ≥0∞) ≤ (I.card + 1 : ℕ) * ε := by
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm] using hmass
  exact (not_lt_of_ge (hmass'.trans (mul_le_mul_left hcount ε))) hbudget

/-- Lower bound for the minimax radius, taking its infimum over all
randomized confidence balls. The upper and lower bounds use the same
geometric definition. -/
theorem radius_lower (A : G →L[ℝ] O) (T : O →L[ℝ] E) (M J : Set O)
    {q t : ℝ} {δ : ℝ≥0∞} (hδ : δ ≤ LowerBounds.standardNormalCDF q)
    (hbudget : (Module.finrank ℝ (T.comp A).toLinearMap.range + 2 : ℕ) *
      LowerBounds.standardNormalCDF (q + t) < 1) :
    ENNReal.ofReal (designRadius A T M J t) ≤ Experiment.radius (observationLaw A) T M J δ := by
  apply le_sInf
  intro r hr
  change Experiment.feasible (observationLaw A) T M J r δ at hr
  by_cases htop : r = ⊤
  · simp [htop]
  have hcaps := cap_of_gaussian_testing A T M J (r := r.toReal) ENNReal.toReal_nonneg hδ hbudget
    (by simpa only [ENNReal.ofReal_toReal htop] using hr)
  have hge : designRadius A T M J t ≤ r.toReal := csInf_le ⟨0, fun _ h ↦ h.1⟩ hcaps
  simpa only [ENNReal.ofReal_toReal htop] using ENNReal.ofReal_le_ofReal hge

end Converse

end ConfidenceBalls.LowDesign
