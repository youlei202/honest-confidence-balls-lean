module

public import ConfidenceBalls.Experiment
public import ConfidenceBalls.LowerReconstruction
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! A random first observation on a large ball converts every randomized
location rule into a rule for the offset based only on the study difference.
The argument integrates the original uniform risk over translations. -/

@[expose] public section

namespace ConfidenceBalls.SingleLower

open Set Metric MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

abbrev Report (V : Type*) := V × ℝ≥0∞

def offsetRisk (P : Measure (E × E)) (κ : Experiment.Rule E E) (cap : ℝ≥0∞) :=
  ∫⁻ ud, κ ud.2 (Experiment.failure (-ud.1) cap) ∂P

def wide (κ : Experiment.Rule E E) (cap : ℝ≥0∞) (d : E) :=
  κ d {p | cap < p.2}

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
theorem measurable_wide (κ : Experiment.Rule E E) (cap : ℝ≥0∞) : Measurable (wide κ cap) :=
  κ.measurable_coe (measurableSet_lt measurable_const measurable_snd)

def observed (θ : E) (z : E × E) : E × E := (θ+z.1,θ+z.1+z.2)

theorem measurable_observed (θ : E) : Measurable (observed θ) := by
  unfold observed
  fun_prop

def reportEvent (κ : Experiment.Rule (E × E) E) (cap : ℝ≥0∞) (θ : E) (z : E × E) :=
  κ (observed θ z) (Experiment.failure θ cap)

private theorem measurable_graph (cap : ℝ≥0∞) :
    MeasurableSet {z : (E × (E × E)) × Report E |
      z.2.2 < edist z.2.1 z.1.1 ∨ cap < z.2.2} := by
  change MeasurableSet ({z : (E × (E × E)) × Report E | z.2.2 < edist z.2.1 z.1.1} ∪
      {z : (E × (E × E)) × Report E | cap < z.2.2})
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).union (measurableSet_lt (by fun_prop) (by fun_prop))

theorem measurable_reportEvent (κ : Experiment.Rule (E × E) E) [IsMarkovKernel κ] (cap : ℝ≥0∞) :
    Measurable (Function.uncurry (reportEvent κ cap)) := by
  let k := κ.comap (fun z : E × (E × E) => observed z.1 z.2) (by unfold observed; fun_prop)
  exact Kernel.measurable_kernel_prodMk_left (κ := k) (measurable_graph cap)

theorem risk_as_integral (P : Measure (E × E)) (κ : Experiment.Rule (E × E) E)
    (θ : E) (cap : ℝ≥0∞) :
    (κ ∘ₘ P.map (observed θ)) (Experiment.failure θ cap) = ∫⁻ z, reportEvent κ cap θ z ∂P := by
  rw [Measure.bind_apply (Experiment.measurable_failure _ _) κ.aemeasurable,
    lintegral_map (κ.measurable_coe (Experiment.measurable_failure _ _)) (measurable_observed θ)]
  rfl

def recenter (x : E) (p : Report E) : Report E := (p.1-x,p.2)

/-- A fixed pseudo-observation x produces a report relative to x. -/
def offsetAt (κ : Experiment.Rule (E × E) E) [IsMarkovKernel κ] :
    Kernel (E × E) (Report E) where
  toFun z := (κ (z.1,z.1+z.2)).map (recenter z.1)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    let k := κ.comap (fun z : E × E => (z.1,z.1+z.2)) (by fun_prop)
    have h := Kernel.measurable_kernel_prodMk_left (κ := k) (hs.preimage
      (show Measurable (fun z : (E × E) × Report E => recenter z.1.1 z.2) by unfold recenter; fun_prop))
    convert h using 1
    funext z
    exact Measure.map_apply (by unfold recenter; fun_prop) hs

instance (κ : Experiment.Rule (E × E) E) [IsMarkovKernel κ] : IsMarkovKernel (offsetAt κ) :=
  ⟨fun z => inferInstanceAs (IsProbabilityMeasure ((κ (z.1,z.1+z.2)).map (recenter z.1)))⟩

/-- Average x independently of the observed difference. -/
def averageOffset (κ : Experiment.Rule (E × E) E) [IsMarkovKernel κ]
    (seed : Measure E) [IsProbabilityMeasure seed] : Experiment.Rule E E :=
  offsetAt κ ∘ₖ (Kernel.const E seed ×ₖ Kernel.id)

instance (κ : Experiment.Rule (E × E) E) [IsMarkovKernel κ] (seed : Measure E)
    [IsProbabilityMeasure seed] : IsMarkovKernel (averageOffset κ seed) := by
  unfold averageOffset
  infer_instance

theorem averageOffset_apply (κ : Experiment.Rule (E × E) E) [IsMarkovKernel κ]
    (seed : Measure E) [IsProbabilityMeasure seed] (d : E) {s : Set (Report E)} (hs : MeasurableSet s) :
    averageOffset κ seed d s = ∫⁻ x, (κ (x,x+d)) (recenter x ⁻¹' s) ∂seed := by
  rw [averageOffset,Kernel.comp_apply' _ _ _ hs,Kernel.prod_apply,Kernel.const_apply,Kernel.id_apply,
    lintegral_prod _ ((offsetAt κ).measurable_coe hs).aemeasurable]
  apply lintegral_congr
  intro x
  rw [lintegral_dirac]
  exact Measure.map_apply (by unfold recenter; fun_prop) hs

omit [BorelSpace E] [SecondCountableTopology E] in
theorem offset_event (κ : Experiment.Rule (E × E) E) (cap : ℝ≥0∞) (x : E) (ud : E × E) :
    κ (x,x+ud.2) (recenter x ⁻¹' Experiment.failure (-ud.1) cap) =
      reportEvent κ cap (x-ud.1) ud := by
  have he : observed (x-ud.1) ud = (x,x+ud.2) := by simp [observed]
  rw [reportEvent,he]
  congr 1
  ext p
  change (p.2 < edist (p.1-x) (-ud.1) ∨ _) ↔ (p.2 < edist p.1 (x-ud.1) ∨ _)
  rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm]
  have h : p.1-x - -ud.1 = p.1-(x-ud.1) := by abel
  rw [h]
  rfl

theorem offset_risk_identity (κ : Experiment.Rule (E × E) E) [IsMarkovKernel κ]
    (seed : Measure E) [IsProbabilityMeasure seed] (P : Measure (E × E)) (cap : ℝ≥0∞) :
    offsetRisk P (averageOffset κ seed) cap =
      ∫⁻ ud, ∫⁻ x, reportEvent κ cap (x-ud.1) ud ∂seed ∂P := by
  unfold offsetRisk
  simp_rw [averageOffset_apply κ seed _ (Experiment.measurable_failure _ _),offset_event]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [SecondCountableTopology E] in
/-- At each dimension the enlargement can be taken to cost at most two,
independently of the size of the truncation radius M. -/
theorem exists_enlargement (μ : Measure E) [μ.IsAddHaarMeasure] (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ μ (ball (0:E) (R+M)) ≤ 2 * μ (ball 0 R) := by
  let k := Module.finrank ℝ E
  have hc : ContinuousAt (fun s : ℝ => s^k) 1 := by fun_prop
  have hnear : ∀ᶠ s in 𝓝[>] (1:ℝ), s^k < 2 := hc.continuousWithinAt.tendsto.eventually
    (gt_mem_nhds (by norm_num : (1:ℝ)^k < 2))
  have habove : ∀ᶠ s in 𝓝[>] (1:ℝ), 1 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hs'⟩ := (habove.and hnear).exists
  have hspos : 0 < s-1 := sub_pos.mpr hs
  let R := (|M|+1)/(s-1)
  have hR : 0 < R := div_pos (by positivity) hspos
  have hR' : R*(s-1)=|M|+1 := by dsimp [R]; field_simp
  have hle : R+M ≤ s*R := by linarith [le_abs_self M]
  refine ⟨R,hR,(measure_mono (ball_subset_ball hle)).trans ?_⟩
  rw [Measure.addHaar_ball_mul_of_pos μ 0 (zero_lt_one.trans hs) R]
  apply mul_le_mul_left
  exact (ENNReal.ofReal_le_ofReal hs'.le).trans_eq (by norm_num)

def ballSeed (μ : Measure E) (R : ℝ) : Measure E :=
  (μ (ball (0:E) R))⁻¹ • μ.restrict (ball 0 R)

omit [BorelSpace E] [SecondCountableTopology E] in
theorem ballSeed_probability (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (ballSeed μ R) := by
  constructor
  simp [ballSeed,ENNReal.inv_mul_cancel (measure_ball_pos μ 0 hR).ne' measure_ball_lt_top.ne]

omit [SecondCountableTopology E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem shifted_ball_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E → ℝ≥0∞) (hf : Measurable f) {u : E} {M R : ℝ} (hu : ‖u‖ ≤ M) :
    ∫⁻ x in ball 0 R, f (x-u) ∂μ ≤ ∫⁻ θ in ball 0 (R+M), f θ ∂μ := by
  have hp := measurePreserving_add_right μ (-u)
  rw [← hp.setLIntegral_comp_preimage (s := ball 0 (R+M)) measurableSet_ball hf]
  simp_rw [sub_eq_add_neg]
  apply lintegral_mono_set
  intro x hx
  change dist (x+-u) 0 < R+M
  rw [dist_zero_right]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (by simpa using hx) (by simpa using hu))

/-- The probability budget of any translated full-data rule survives
averaging, with an explicit volume factor and an additive anchor tail. -/
theorem average_risk_bound (μ : Measure E) [μ.IsAddHaarMeasure]
    (κ : Experiment.Rule (E × E) E) [IsMarkovKernel κ] (P : Measure (E × E)) [IsProbabilityMeasure P]
    {M R : ℝ} (hR : 0 < R) {cap δ η : ℝ≥0∞}
    (hvol : μ (ball (0:E) (R+M)) ≤ 2*μ (ball 0 R))
    (htail : P {z | M < ‖z.1‖} ≤ η)
    (hvalid : ∀ θ, (κ ∘ₘ P.map (observed θ)) (Experiment.failure θ cap) ≤ δ) :
    let _ := ballSeed_probability μ hR
    offsetRisk P (averageOffset κ (ballSeed μ R)) cap ≤ 2*δ + η := by
  let _ := ballSeed_probability μ hR
  let A := ball (0:E) R
  let B := ball (0:E) (R+M)
  let safe := {ud : E × E | ‖ud.1‖ ≤ M}
  let c := (μ A)⁻¹
  let f := reportEvent κ cap
  have hm := measurable_reportEvent κ cap
  have hsafe : MeasurableSet safe := measurableSet_le (by fun_prop) measurable_const
  have hspl (ud : E × E) (hu : ud ∈ safe) :
      ∫⁻ x, f (x-ud.1) ud ∂ballSeed μ R ≤ c * ∫⁻ θ in B, f θ ud ∂μ := by
    rw [ballSeed,lintegral_smul_measure,smul_eq_mul]
    exact mul_le_mul_right (shifted_ball_integral μ _ (hm.comp (measurable_id.prodMk measurable_const)) hu) c
  have hunif (θ : E) : ∫⁻ z, f θ z ∂P ≤ δ := by
    simpa only [risk_as_integral] using hvalid θ
  dsimp only
  rw [offset_risk_identity,← lintegral_add_compl _ hsafe]
  apply add_le_add
  · calc
      _ ≤ ∫⁻ ud in safe, c * ∫⁻ θ in B, f θ ud ∂μ ∂P := setLIntegral_mono' hsafe hspl
      _ ≤ ∫⁻ ud, c * ∫⁻ θ in B, f θ ud ∂μ ∂P := setLIntegral_le_lintegral _ _
      _ = c * ∫⁻ θ in B, ∫⁻ ud, f θ ud ∂P ∂μ := by
        have hswap : Measurable (Function.uncurry (fun (ud : E × E) (θ : E) => f θ ud)) :=
          hm.comp measurable_swap
        have hmeas : Measurable (fun ud => ∫⁻ θ in B, f θ ud ∂μ) := hswap.lintegral_prod_right'
        rw [lintegral_const_mul c hmeas]
        exact congrArg (c * ·) (lintegral_lintegral_swap (μ := P) (ν := μ.restrict B) hswap.aemeasurable)
      _ ≤ c * (δ * μ B) := by
        apply mul_le_mul_right
        simpa [B] using (lintegral_mono (μ := μ.restrict B) fun θ => hunif θ)
      _ ≤ c * (δ * (2*μ A)) := mul_le_mul_right (mul_le_mul_right hvol δ) c
      _ = 2*δ := by
        calc
          _ = (c*μ A)*(2*δ) := by ac_rfl
          _ = _ := by rw [show c*μ A=1 from ENNReal.inv_mul_cancel (measure_ball_pos μ 0 hR).ne' measure_ball_lt_top.ne,one_mul]
  · have hb (ud : E × E) : ∫⁻ x, f (x-ud.1) ud ∂ballSeed μ R ≤ 1 := by
      simpa using (lintegral_mono (μ := ballSeed μ R)
        (f := fun x => f (x-ud.1) ud) (g := fun _ => 1) fun _ => prob_le_one)
    calc
      _ ≤ ∫⁻ _ in safeᶜ, (1:ℝ≥0∞) ∂P := lintegral_mono fun ud => hb ud
      _ = P {z | M < ‖z.1‖} := by simp [safe,Set.compl_ofPred]
      _ ≤ η := htail

omit [SecondCountableTopology E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem exists_norm_cutoff (ν : Measure E) [IsFiniteMeasure ν] {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ M : ℝ, ν {x | M < ‖x‖} ≤ η := by
  let K (j : ℕ) := {x : E | (j : ℝ) < ‖x‖}
  have hanti : Antitone K := fun i j hij _ hx =>
    (Nat.cast_le.mpr hij : (i:ℝ) ≤ j).trans_lt hx
  have hint : ⋂ j, K j = ∅ := by
    apply subset_empty_iff.mp
    intro x hx
    obtain ⟨j,hj⟩ := exists_nat_ge ‖x‖
    exact (not_lt.mpr hj ((mem_iInter.mp hx) j)).elim
  have hlim := tendsto_measure_iInter_atTop (μ := ν)
    (fun j => (measurableSet_lt measurable_const (by fun_prop : Measurable (norm : E → ℝ))).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hint,measure_empty] at hlim
  obtain ⟨j,hj⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  exact ⟨j,(show ν (K j) < η from hj).le⟩

omit [BorelSpace E] [SecondCountableTopology E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem wide_le_risk (P : Measure (E × E)) (κ : Experiment.Rule E E) (cap : ℝ≥0∞) :
    ∫⁻ d, wide κ cap d ∂(P.map Prod.snd) ≤ offsetRisk P κ cap := by
  rw [lintegral_map (measurable_wide _ _) measurable_snd]
  exact lintegral_mono fun ud => measure_mono fun _ h => Or.inr h

/-- A common bounded-location averaging distribution serves every bias state
simultaneously. The original feasible rule can depend arbitrarily on the
anchor as well as the diagnostic. -/
theorem exists_offset_of_feasible
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure E) [IsProbabilityMeasure ν]
    (P : E → Measure (E × E)) [∀ b, IsProbabilityMeasure (P b)]
    (hmarg : ∀ b, (P b).map Prod.fst = ν) (H : Set E) {cap δ η : ℝ≥0∞} (hη : 0 < η)
    (h : Experiment.feasible (fun s : E × E => (P s.2).map (observed s.1)) Prod.fst
      Set.univ (Prod.snd ⁻¹' H) cap δ) :
    ∃ κ : Experiment.Rule E E, IsMarkovKernel κ ∧
      (∀ b, offsetRisk (P b) κ ⊤ ≤ 2*δ+η) ∧
      (∀ b ∈ H, ∫⁻ d, wide κ cap d ∂((P b).map Prod.snd) ≤ 2*δ+η) := by
  obtain ⟨k,hk,hcov,hwidth⟩ := h
  let _ := hk
  obtain ⟨M,hM⟩ := exists_norm_cutoff ν hη
  obtain ⟨R,hR,hvol⟩ := exists_enlargement μ M
  let _ := ballSeed_probability μ hR
  have htail (b : E) : (P b) {ud | M < ‖ud.1‖} ≤ η := by
    rw [← hmarg b,Measure.map_apply measurable_fst
      (measurableSet_lt measurable_const (by fun_prop : Measurable (norm : E → ℝ)))] at hM
    exact hM
  refine ⟨averageOffset k (ballSeed μ R),inferInstance,?_,?_⟩
  · intro b
    exact average_risk_bound μ k (P b) hR hvol (htail b) (fun θ => hcov (θ,b) trivial)
  · intro b hb
    exact (wide_le_risk _ _ _).trans
      (average_risk_bound μ k (P b) hR hvol (htail b) (fun θ => hwidth (θ,b) hb))

end
end ConfidenceBalls.SingleLower
