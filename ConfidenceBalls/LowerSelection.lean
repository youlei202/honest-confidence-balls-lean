module

public import ConfidenceBalls.LowerDesign
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section

/-!
# A simultaneous relative guarantee, including zero-radius faces

For positive optimal radius a measurable grid center suffices at any
relative tolerance. At zero radius, the limit of progressively finer grid
choices equals every feasible target. This yields a single rule without a
lower bound on the positive widths of the nominal faces.
-/

open Set MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ProbabilityTheory ENNReal Topology

namespace ConfidenceBalls.LowDesign

private theorem grid_pick {O : Type*} [MeasurableSpace O] (f : ℕ → O → ℝ)
    (hf : ∀ j, Measurable (f j)) (tol : O → ℝ) (htol : Measurable tol)
    (hpos : ∀ z, 0 < tol z) :
    ∃ p : O → ℕ, Measurable p ∧ ∀ z, f (p z) z < (⨅ j, f j z) + tol z := by
  classical
  have h (z : O) : ∃ k, f k z < (⨅ j, f j z) + tol z :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (hpos z))
  exact ⟨fun z ↦ Nat.find (h z), measurable_find h
    (fun k ↦ measurableSet_lt (hf k) ((Measurable.iInf hf).add htol)), fun z ↦ Nat.find_spec (h z)⟩

theorem simultaneous_relative_rule {G O E : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup O] [NormedSpace ℝ O]
    [MeasurableSpace O] [BorelSpace O] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SeparableSpace E] [CompleteSpace E]
    (A : G →L[ℝ] O) (T : O →L[ℝ] E) {M : Set O} (hM : IsClosed M)
    {t η : ℝ} (ht : 0 ≤ t) (hη : 0 < η) :
    ∃ κ : Experiment.Rule O E, IsMarkovKernel κ ∧
      Experiment.valid (observationLaw A) T κ M ⊤ ((stdGaussian G) {g | t < ‖g‖}) ∧
      ∀ J ⊆ M, Experiment.valid (observationLaw A) T κ J
        (ENNReal.ofReal ((1+η) * designRadius A T M J t)) ((stdGaussian G) {g | t < ‖g‖}) := by
  classical
  let grid := denseSeq E
  let f (k : ℕ) (z : O) := extent A T M t z (grid k)
  let best (z : O) := ⨅ k, f k z
  have hf (k : ℕ) : Measurable (f k) := measurable_extent_closed A T hM ht _
  have hb : Measurable best := Measurable.iInf hf
  have hbounded (z : O) : BddBelow (range fun k ↦ f k z) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact extent_nonneg A T M ht z _⟩
  have hnon (z : O) : 0 ≤ best z := le_ciInf fun k ↦ extent_nonneg A T M ht z (grid k)
  let tol (z : O) := if best z = 0 then 1 else η * best z
  have hzero : MeasurableSet {z | best z = 0} := measurableSet_eq_fun hb measurable_const
  have htol : Measurable tol := measurable_const.ite hzero (measurable_const.mul hb)
  have hpos (z : O) : 0 < tol z := by
    dsimp [tol]
    split_ifs with h
    · norm_num
    · exact mul_pos hη (lt_of_le_of_ne (hnon z) (Ne.symm h))
  obtain ⟨pick, hpick, hchoice⟩ := grid_pick f hf tol htol hpos
  have hfine (n : ℕ) := grid_pick f hf (fun _ ↦ 1 / ((n : ℝ) + 1)) measurable_const
    (fun _ ↦ by positivity)
  choose ix hix hnear using hfine
  let seq (n : ℕ) (z : O) := grid (ix n z)
  let limit (z : O) := limUnder atTop (seq · z)
  have hseq (n : ℕ) : Measurable (seq n) := (measurable_of_countable grid).comp (hix n)
  have hlim : Measurable limit :=
    (StronglyMeasurable.limUnder (l := atTop) fun n ↦ (hseq n).stronglyMeasurable).measurable
  let center (z : O) := if best z = 0 then limit z else grid (pick z)
  let radius (z : O) := (1+η) * best z
  have hcenter : Measurable center := hlim.ite hzero ((measurable_of_countable grid).comp hpick)
  have hradius : Measurable radius := measurable_const.mul hb
  have covers (m : O) (hm : m ∈ M) (z : O) (hz : compatible A t z m) :
      dist (center z) (T m) ≤ radius z := by
    by_cases h : best z = 0
    · have hconv : Tendsto (seq · z) atTop (𝓝 (T m)) := by
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
          with n hn
        have hn' := hnear n z
        change f (ix n z) z < best z + _ at hn'
        rw [h, zero_add] at hn'
        exact (extent_covers A T ht (seq n z) hm hz).trans_lt (hn'.trans hn)
      simp [center, h, limit, hconv.limUnder_eq, radius]
    · have hx := hchoice z
      change f (pick z) z < best z + tol z at hx
      rw [show tol z = η * best z by simp [tol, h]] at hx
      have hcover := extent_covers A T ht (grid (pick z)) hm hz
      change dist (grid (pick z)) (T m) ≤ f (pick z) z at hcover
      simp only [center, h, ite_false, radius]
      linarith
  have upper (J : Set O) (z : O) (hz : ∃ m ∈ J, compatible A t z m) :
      best z ≤ designRadius A T M J t := by
    apply le_csInf ⟨_, anchor_cap A T M J ht⟩
    intro r hr
    obtain ⟨c, hc⟩ := hr.2 z hz
    apply le_of_forall_gt_imp_ge_of_dense
    intro b hb'
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq E) c (b-r) (sub_pos.mpr hb')
    have hfk := extent_le_of_enclosing A T hr.1 hc (grid k)
    apply (ciInf_le (hbounded z) k).trans
    change f k z ≤ _ at hfk
    have hdist : dist (grid k) c < b-r := by simpa only [dist_comm] using hk
    linarith
  let report z := (center z, ENNReal.ofReal (radius z))
  have hreport : Measurable report := hcenter.prodMk hradius.ennreal_ofReal
  let κ := Kernel.deterministic report hreport
  have hvalid (m : O) (hm : m ∈ M) (cap : ℝ≥0∞)
      (hw : ∀ z, compatible A t z m → ENNReal.ofReal (radius z) ≤ cap) :
      (κ ∘ₘ observationLaw A m) (Experiment.failure (T m) cap) ≤
        (stdGaussian G) {g | t < ‖g‖} := by
    rw [Measure.deterministic_comp_eq_map, observationLaw,
      Measure.map_apply hreport (Experiment.measurable_failure _ _),
      Measure.map_apply (show Measurable (fun g : G ↦ m + A g) by fun_prop)
        (hreport (Experiment.measurable_failure _ _))]
    apply measure_mono
    intro g hg
    change t < ‖g‖
    by_contra! h
    have hfit : compatible A t (m + A g) m := ⟨g, h, rfl⟩
    have he : edist (center (m + A g)) (T m) ≤ ENNReal.ofReal (radius (m + A g)) := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (covers m hm _ hfit)
    exact hg.elim he.not_gt (hw _ hfit).not_gt
  refine ⟨κ, inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _)),
    fun m hm ↦ hvalid m hm _ (fun _ _ ↦ le_top), ?_⟩
  intro J hJ m hm
  exact hvalid m (hJ hm) _ (fun z hz ↦ ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (upper J z ⟨m, hm, hz⟩) (by linarith)))

end ConfidenceBalls.LowDesign
