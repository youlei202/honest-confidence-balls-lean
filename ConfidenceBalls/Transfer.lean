module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transferring error probabilities between experiments

The inputs to the raw-sample comparison are an upper bound on a density on a
central region and a tail bound under the raw law. The pilot and the reported
ball may both be randomized. All bounds below concern measures of events.
The Fourier estimates and the construction of the pilot are analytic inputs.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace ConfidenceBalls.Transfer

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every measurable event that is small under the state law is small under
the reference law on the specified region. This is the direction used in a
lower bound with one common reference experiment. -/
def SmallEventBound (state reference : Measure Ω) (region : Set Ω)
    (stateError referenceError : ℝ≥0∞) : Prop :=
  ∀ E, MeasurableSet E → state E ≤ stateError → reference (region ∩ E) ≤ referenceError

/-- Mapping coordinates preserves a testing comparison. The map can be
noninjective, for example when representing a singular Gaussian experiment. -/
theorem smallEventBound_map {Y : Type*} [MeasurableSpace Y]
    (state reference : Measure Ω) {T : Ω → Y} (hT : Measurable T)
    {region : Set Y} (hregion : MeasurableSet region) {δ ε : ℝ≥0∞}
    (h : SmallEventBound state reference (T ⁻¹' region) δ ε) :
    SmallEventBound (state.map T) (reference.map T) region δ ε := by
  intro E hE hsmall
  rw [Measure.map_apply hT (hregion.inter hE)]
  exact h _ (hT hE) ((Measure.map_apply hT hE).symm.trans_le hsmall)

/-- Integrating an almost-everywhere bound for densities on a measurable set. -/
theorem withDensity_on_event (base : Measure Ω) {f g : Ω → ℝ≥0∞}
    {E : Set Ω} (hE : MeasurableSet E) (hg : Measurable g) (c : ℝ≥0∞)
    (hfg : ∀ᵐ x ∂base, x ∈ E → f x ≤ c * g x) :
    base.withDensity f E ≤ c * base.withDensity g E := by
  rw [withDensity_apply f hE, withDensity_apply g hE, ← lintegral_const_mul c hg]
  exact setLIntegral_mono_ae' hE hfg

/-- A bound on the central region yields an inequality for every measurable
failure event. Only the raw law needs a tail bound. -/
theorem central_density_transfer (base : Measure Ω) {f g : Ω → ℝ≥0∞}
    (hg : Measurable g) {central E : Set Ω} (hcentral : MeasurableSet central)
    (hE : MeasurableSet E) (c tail : ℝ≥0∞)
    (hfg : ∀ᵐ x ∂base, x ∈ central → f x ≤ c * g x)
    (htail : base.withDensity f centralᶜ ≤ tail) :
    base.withDensity f E ≤ c * base.withDensity g E + tail := by
  calc
    base.withDensity f E ≤ base.withDensity f (E ∩ central) +
        base.withDensity f (E \ central) := measure_le_inter_add_sdiff _ _ _
    _ ≤ c * base.withDensity g (E ∩ central) + tail := by
      apply add_le_add
      · exact withDensity_on_event base (hE.inter hcentral) hg c
          (hfg.mono fun _ hx h ↦ hx h.2)
      · exact (measure_mono (show E \ central ⊆ centralᶜ from fun _ hx ↦ hx.2)).trans htail
    _ ≤ c * base.withDensity g E + tail :=
      add_le_add_left (mul_le_mul_right (measure_mono inter_subset_left) _) _

/-- A local likelihood bound gives the small-event hypothesis of the
finite-witness lower bound, without charging the mass outside the region. -/
theorem smallEventBound_of_density (base : Measure Ω) {f g : Ω → ℝ≥0∞}
    (hg : Measurable g) {region : Set Ω} (hregion : MeasurableSet region)
    (c δ : ℝ≥0∞) (hfg : ∀ᵐ x ∂base, x ∈ region → f x ≤ c * g x) :
    SmallEventBound (base.withDensity g) (base.withDensity f) region δ (c * δ) := by
  intro E hE hsmall
  exact (withDensity_on_event base (hregion.inter hE) hg c
    (hfg.mono fun _ hx h ↦ hx h.1)).trans
      (mul_le_mul_right ((measure_mono inter_subset_right).trans hsmall) _)

/-- Likelihood-ratio threshold comparison (Neyman–Pearson). Among events
with state mass at most that of `cut`, the cut has the largest reference
mass. Ties on the likelihood threshold are permitted. -/
theorem likelihood_cut_maximizes (base : Measure Ω) {f g : Ω → ℝ≥0∞}
    (hg : Measurable g) [IsFiniteMeasure (base.withDensity g)]
    {cut E : Set Ω} (hcut : MeasurableSet cut) (hE : MeasurableSet E) (c : ℝ≥0∞)
    (habove : ∀ᵐ x ∂base, x ∈ cut → c * g x ≤ f x)
    (hbelow : ∀ᵐ x ∂base, x ∉ cut → f x ≤ c * g x)
    (hsize : base.withDensity g E ≤ base.withDensity g cut) :
    base.withDensity f E ≤ base.withDensity f cut := by
  have hdiff : base.withDensity g (E \ cut) ≤ base.withDensity g (cut \ E) := by
    apply ENNReal.le_of_add_le_add_left (measure_ne_top (base.withDensity g) (E ∩ cut))
    calc
      _ = base.withDensity g E := measure_inter_add_sdiff E hcut
      _ ≤ base.withDensity g cut := hsize
      _ = base.withDensity g (E ∩ cut) + base.withDensity g (cut \ E) := by
        rw [inter_comm, measure_inter_add_sdiff _ hE]
  have hlower : c * base.withDensity g (cut \ E) ≤ base.withDensity f (cut \ E) := by
    rw [withDensity_apply g (hcut.diff hE), withDensity_apply f (hcut.diff hE),
      ← lintegral_const_mul c hg]
    exact setLIntegral_mono_ae' (hcut.diff hE) (habove.mono fun _ hx h ↦ hx h.1)
  have hcross : base.withDensity f (E \ cut) ≤ base.withDensity f (cut \ E) :=
    (withDensity_on_event base (hE.diff hcut) hg c
      (hbelow.mono fun _ hx h ↦ hx h.2)).trans
        ((mul_le_mul_right hdiff _).trans hlower)
  calc
    _ = base.withDensity f (E ∩ cut) + base.withDensity f (E \ cut) :=
      (measure_inter_add_sdiff E hcut).symm
    _ ≤ base.withDensity f (E ∩ cut) + base.withDensity f (cut \ E) :=
      add_le_add_right hcross _
    _ = _ := by rw [inter_comm, measure_inter_add_sdiff _ hE]

/-- The same optimal likelihood cut bounds every event reported by an
arbitrary Markov kernel. In the joint observation/report experiment the
likelihood still depends only on the observation. -/
theorem likelihood_cut_kernel {Y : Type*} [MeasurableSpace Y]
    (base : Measure Ω) [SFinite base] {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [IsFiniteMeasure (base.withDensity g)] (κ : Kernel Ω Y) [IsMarkovKernel κ]
    {cut : Set Ω} {E : Set Y} (hcut : MeasurableSet cut) (hE : MeasurableSet E) (c : ℝ≥0∞)
    (habove : ∀ x ∈ cut, c * g x ≤ f x) (hbelow : ∀ x ∉ cut, f x ≤ c * g x)
    (hsize : (κ ∘ₘ base.withDensity g) E ≤ base.withDensity g cut) :
    (κ ∘ₘ base.withDensity f) E ≤ base.withDensity f cut := by
  have hfst (p : Ω → ℝ≥0∞) (hp : Measurable p) :
      (base ⊗ₘ κ).withDensity (fun z ↦ p z.1) (Prod.fst ⁻¹' cut) =
        base.withDensity p cut := by
    rw [← Measure.withDensity_compProd hp, ← Measure.fst_apply hcut, Measure.fst_compProd]
  have hsnd (p : Ω → ℝ≥0∞) (hp : Measurable p) :
      (base ⊗ₘ κ).withDensity (fun z ↦ p z.1) (Prod.snd ⁻¹' E) =
        (κ ∘ₘ base.withDensity p) E := by
    rw [← Measure.withDensity_compProd hp, ← Measure.snd_apply hE, Measure.snd_compProd]
  have : IsFiniteMeasure ((base ⊗ₘ κ).withDensity (fun z ↦ g z.1)) := by
    rw [← Measure.withDensity_compProd hg]
    infer_instance
  have size := (hsnd g hg).trans_le (hsize.trans_eq (hfst g hg).symm)
  have optimal := likelihood_cut_maximizes (base ⊗ₘ κ)
    (f := fun z : Ω × Y ↦ f z.1) (g := fun z : Ω × Y ↦ g z.1)
    (hg.comp measurable_fst) (cut := Prod.fst ⁻¹' cut) (E := Prod.snd ⁻¹' E)
    (measurable_fst hcut) (measurable_snd hE) c
    (ae_of_all _ fun z hz ↦ habove z.1 hz) (ae_of_all _ fun z hz ↦ hbelow z.1 hz) size
  exact (hsnd f hf).symm.trans_le (optimal.trans_eq (hfst f hf))

/-- Independent external randomization preserves the same additive tail
budget. The failure event may depend on the seed and on the observation. -/
theorem transfer_independent_seed {Seed : Type*} [MeasurableSpace Seed]
    (seed : Measure Seed) [IsProbabilityMeasure seed]
    (raw reference : Measure Ω) [SFinite raw] [SFinite reference]
    (c tail : ℝ≥0∞)
    (hcompare : ∀ E, MeasurableSet E → raw E ≤ c * reference E + tail)
    {failure : Set (Seed × Ω)} (hfailure : MeasurableSet failure) :
    (seed.prod raw) failure ≤ c * (seed.prod reference) failure + tail := by
  rw [Measure.prod_apply hfailure, Measure.prod_apply hfailure]
  calc
    _ ≤ ∫⁻ s, (c * reference (Prod.mk s ⁻¹' failure) + tail) ∂seed :=
      lintegral_mono fun s ↦ hcompare _ ((measurable_const.prodMk measurable_id) hfailure)
    _ = _ := by
      rw [lintegral_add_right _ measurable_const,
        lintegral_const_mul c (measurable_measure_prodMk_left hfailure)]
      simp

/-- Conditional comparison on good pilots transfers a joint failure event.
The rule may depend on the pilot. `raw` is the conditional law actually
sampled and `reference` is the pilot-dependent reference experiment. -/
theorem pilot_failure_budget {Pilot : Type*} [MeasurableSpace Pilot]
    (pilot : Measure Pilot) [IsProbabilityMeasure pilot] (raw reference : Kernel Pilot Ω)
    [IsMarkovKernel raw] {good : Set Pilot} (hgood : MeasurableSet good)
    {failure : Set (Pilot × Ω)} (hfailure : MeasurableSet failure)
    (c δ tail pilotError : ℝ≥0∞) (hpilot : pilot goodᶜ ≤ pilotError)
    (hcompare : ∀ s ∈ good, ∀ E, MeasurableSet E → raw s E ≤ c * reference s E + tail)
    (hcalibrate : ∀ s ∈ good, reference s (Prod.mk s ⁻¹' failure) ≤ δ) :
    (pilot ⊗ₘ raw) failure ≤ c * δ + tail + pilotError := by
  rw [Measure.compProd_apply hfailure, ← lintegral_add_compl _ hgood]
  apply add_le_add
  · calc
      _ ≤ ∫⁻ _ in good, (c * δ + tail) ∂pilot := by
        apply setLIntegral_mono' hgood
        intro s hs
        exact (hcompare s hs _ ((measurable_const.prodMk measurable_id) hfailure)).trans
          (add_le_add_left (mul_le_mul_right (hcalibrate s hs) _) _)
      _ = (c * δ + tail) * pilot good := by simp
      _ ≤ (c * δ + tail) * 1 := mul_le_mul_right prob_le_one _
      _ = _ := mul_one _
  · calc
      _ ≤ ∫⁻ _ in goodᶜ, (1 : ℝ≥0∞) ∂pilot :=
        lintegral_mono fun _ ↦ prob_le_one
      _ = pilot goodᶜ := by simp
      _ ≤ _ := hpilot

/-- Reference level `δ/4` suffices when the multiplicative distortion is at
most two and both the raw tail and the pilot error are at most `δ/4`. -/
theorem quarter_budget {c ref tail pilot δ : ℝ≥0∞} (hc : c ≤ 2)
    (href : ref ≤ 4⁻¹ * δ) (htail : tail ≤ 4⁻¹ * δ) (hpilot : pilot ≤ 4⁻¹ * δ) :
    c * ref + tail + pilot ≤ δ := by
  calc
    _ ≤ 2 * (4⁻¹ * δ) + 4⁻¹ * δ + 4⁻¹ * δ :=
      add_le_add (add_le_add (mul_le_mul' hc href) htail) hpilot
    _ = (2 * 4⁻¹ + 4⁻¹ + 4⁻¹) * δ := by ring
    _ = (4 * (4 : ℝ≥0∞)⁻¹) * δ := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- In the contact regime, a log-density error tending to zero and a fixed
multiple of `exp(-5L)` in combined pilot and tail error are absorbed by
calibrating at `L + log 4`. The bound holds on any index filter. -/
theorem eventual_contact_budget {ι : Type*} {l : Filter ι} {L err : ι → ℝ}
    (hL : Filter.Tendsto L l Filter.atTop) (herr : Filter.Tendsto err l (nhds 0)) (C : ℝ) :
    ∀ᶠ i in l, Real.exp (err i) * Real.exp (-(L i + Real.log 4)) +
      C * Real.exp (-(5 * L i)) ≤ Real.exp (-L i) := by
  have hfirst : Filter.Tendsto (fun i ↦ Real.exp (err i) / 4) l (nhds (1 / 4 : ℝ)) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp herr).div_const 4
  have htail : Filter.Tendsto (fun i ↦ Real.exp ((-4 : ℝ) * L i)) l (nhds 0) :=
    Real.tendsto_exp_atBot.comp (hL.const_mul_atTop_of_neg (by norm_num))
  have hratio : Filter.Tendsto (fun i ↦ Real.exp (err i) / 4 + C * Real.exp (-4 * L i))
      l (nhds (1 / 4 : ℝ)) := by simpa using hfirst.add (htail.const_mul C)
  filter_upwards [hratio.eventually (gt_mem_nhds (show (1 / 4 : ℝ) < 1 by norm_num))]
    with i hi
  have href : Real.exp (-(L i + Real.log 4)) = Real.exp (-L i) / 4 := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 4), Real.exp_log (by norm_num)]
    ring
  have hsplit : Real.exp (-(5 * L i)) = Real.exp (-4 * L i) * Real.exp (-L i) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (err i) / 4 + C * Real.exp (-4 * L i)) * Real.exp (-L i) := by
      rw [href, hsplit]
      ring
    _ ≤ 1 * Real.exp (-L i) := mul_le_mul_of_nonneg_right hi.le (Real.exp_nonneg _)
    _ = _ := one_mul _

/-- Exact reconstruction gives the lower-bound direction. Any randomized
decision on the full sample can be run on the summary by simulating that
sample first. The same reconstruction kernel must work for all states. -/
theorem decisions_of_reconstruction {State Summary Full Decision : Type*}
    [MeasurableSpace Summary] [MeasurableSpace Full] [MeasurableSpace Decision]
    (summary : State → Measure Summary) (full : State → Measure Full)
    (simulate : Kernel Summary Full) (rule : Kernel Full Decision)
    (hexact : ∀ θ, simulate ∘ₘ summary θ = full θ) (θ : State) :
    (rule ∘ₖ simulate) ∘ₘ summary θ = rule ∘ₘ full θ := by
  rw [← Measure.comp_assoc, hexact]

end ConfidenceBalls.Transfer
