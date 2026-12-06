module

public import ConfidenceBalls.RawSampleKernel
public import ConfidenceBalls.Experiment

/-! Gaussian calibration of an arbitrary randomized confidence-ball kernel
transfers to the same decision on the raw rows. The ball rule may depend
on the observed covariance code. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

def thresholdSeed : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure thresholdSeed := by
  constructor
  rw [thresholdSeed,Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num

theorem threshold_mass {a : ℝ≥0∞} (ha : a≤1) : thresholdSeed (Iic a.toReal)=a := by
  have hn : a≠⊤ := (lt_of_le_of_lt ha (by simp)).ne
  have h₁ : a.toReal≤1 := by simpa only [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal hn ENNReal.one_ne_top).2 ha
  rw [thresholdSeed,Measure.restrict_apply measurableSet_Iic,Iic_inter_Ioc_of_le h₁,Real.volume_Ioc,sub_zero,ENNReal.ofReal_toReal hn]

theorem subgraph_area {Y : Type*} [MeasurableSpace Y] (P : Measure Y) [SFinite P] (f : Y→ℝ≥0∞)
    (hf : Measurable f) (h1 : ∀y,f y≤1) :
    (thresholdSeed.prod P) {z : ℝ×Y | z.1≤(f z.2).toReal}=∫⁻x,f x ∂P := by
  have hE : MeasurableSet {z : ℝ×Y | z.1≤(f z.2).toReal} := measurableSet_le (measurable_fst : Measurable (Prod.fst : ℝ×Y→ℝ)) (ENNReal.measurable_toReal.comp (hf.comp measurable_snd))
  rw [Measure.prod_apply_symm hE]
  apply lintegral_congr
  intro x
  exact threshold_mass (h1 x)

theorem compare_bounded_test {X : Type*} [MeasurableSpace X] (P Q : Measure X) [SFinite P] [SFinite Q]
    {c tail : ℝ≥0∞} (H : ∀E,MeasurableSet E → P E≤c*Q E+tail) (f : X→ℝ≥0∞) (hf : Measurable f) (h1 : ∀x,f x≤1) :
    (∫⁻x,f x ∂P)≤c*(∫⁻x,f x ∂Q)+tail := by
  have hE : MeasurableSet {z : ℝ×X | z.1≤(f z.2).toReal} := measurableSet_le (measurable_fst : Measurable (Prod.fst : ℝ×X→ℝ)) (ENNReal.measurable_toReal.comp (hf.comp measurable_snd))
  rw [← subgraph_area P f hf h1,← subgraph_area Q f hf h1]
  exact Transfer.transfer_independent_seed thresholdSeed P Q c tail H hE

def selectedRule {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (κ : ShapeCode→Kernel X Y) : Kernel (ShapeCode×X) Y :=
  ⟨fun z => κ z.1 z.2,measurable_from_prod_countable_right (fun j => (κ j).measurable)⟩

instance {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (κ : ShapeCode→Kernel X Y) [∀j,IsMarkovKernel (κ j)] :
    IsMarkovKernel (selectedRule κ) := ⟨fun z => (inferInstance : IsProbabilityMeasure (κ z.1 z.2))⟩

theorem PilotComparison.decision {d n : ℕ} {pilot : Measure ShapeCode} [IsProbabilityMeasure pilot] {M : ShapeCode→Measure (V d)}
    {θ : V d} {F : V d≃L[ℝ] V d} {A : ShapeCode→V d≃L[ℝ] V d} {L η e : ℝ}
    (h : PilotComparison pilot M θ F A n L η e) (hM : ∀z,IsProbabilityMeasure (M z))
    {Y : Type*} [MeasurableSpace Y] (κ : ShapeCode→Kernel (V d) Y) [∀j,IsMarkovKernel (κ j)]
    {E : Set Y} (hE : MeasurableSet E) {δ : ℝ≥0∞}
    (hcal : ∀j,RelativeShape F (A j) η → (κ j ∘ₘ physicalReference θ (A j).toContinuousLinearMap n) E≤δ) :
    (selectedRule κ ∘ₘ (pilot ⊗ₘ codeKernel M)) E≤ENNReal.ofReal (exp e)*δ+ENNReal.ofReal (exp (-2*L))+ENNReal.ofReal (exp (-5*L)) := by
  let _ : IsMarkovKernel (codeKernel M) := ⟨hM⟩
  let f (z : ShapeCode×V d) := selectedRule κ z E
  have hf : Measurable f := (selectedRule κ).measurable_coe hE
  let bad := {j : ShapeCode | ¬ RelativeShape F (A j) η}
  have hb : MeasurableSet bad := bad.to_countable.measurableSet
  let c := ENNReal.ofReal (exp e)*δ+ENNReal.ofReal (exp (-2*L))
  rw [Measure.bind_apply hE (selectedRule κ).aemeasurable,Measure.lintegral_compProd hf]
  calc
    _ ≤ ∫⁻j, c+bad.indicator (fun _ => (1:ℝ≥0∞)) j ∂pilot := by
      apply lintegral_mono
      intro j
      let _ := hM j
      change (∫⁻ x,κ j x E ∂M j)≤c+bad.indicator (fun _ => (1:ℝ≥0∞)) j
      by_cases hj : j∈bad
      · rw [Set.indicator_of_mem hj]
        exact ((lintegral_mono (g := fun _ => (1:ℝ≥0∞)) (fun _ => prob_le_one)).trans (by simp)).trans (le_add_self : (1:ℝ≥0∞)≤c+1)
      · rw [Set.indicator_of_notMem hj,add_zero]
        have hj' : RelativeShape F (A j) η := Classical.not_not.mp hj
        have HG := hcal j hj'
        rw [Measure.bind_apply hE (κ j).aemeasurable] at HG
        apply (compare_bounded_test (M j) (physicalReference θ (A j).toContinuousLinearMap n) (h.cond j hj') _ ((κ j).measurable_coe hE) (fun _ => prob_le_one)).trans
        exact add_le_add_left (mul_le_mul_right HG _) _
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const,lintegral_indicator hb,lintegral_const,setLIntegral_const,measure_univ,mul_one,one_mul]
      exact add_le_add_right h.bad _

theorem raw_ball_at {d n : ℕ} {pilot : Measure ShapeCode} [IsProbabilityMeasure pilot] {M : ShapeCode→Measure (V d)}
    {θ : V d} {F : V d≃L[ℝ] V d} {A : ShapeCode→V d≃L[ℝ] V d} {L η e : ℝ}
    (h : PilotComparison pilot M θ F A n L η e) (hM : ∀z,IsProbabilityMeasure (M z))
    {X : Type*} [MeasurableSpace X] (P : Measure X) (compress : Kernel X (ShapeCode×V d))
    (hcompress : compress ∘ₘ P=pilot ⊗ₘ codeKernel M) {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (κ : ShapeCode→Experiment.Rule (V d) Y) [∀j,IsMarkovKernel (κ j)] (target : Y) (cap δ : ℝ≥0∞)
    (hcal : ∀j,RelativeShape F (A j) η → (κ j ∘ₘ physicalReference θ (A j).toContinuousLinearMap n) (Experiment.failure target cap)≤δ) :
    ((selectedRule κ ∘ₖ compress) ∘ₘ P) (Experiment.failure target cap)≤
      ENNReal.ofReal (exp e)*δ+ENNReal.ofReal (exp (-2*L))+ENNReal.ofReal (exp (-5*L)) := by
  rw [← Measure.comp_assoc,hcompress]
  exact h.decision hM κ (Experiment.measurable_failure ..) hcal

end
end ConfidenceBalls.Raw
