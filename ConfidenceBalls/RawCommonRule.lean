module

public import ConfidenceBalls.RawBallBudget
public import ConfidenceBalls.RawRadiusLower

/-! A single randomized ball rule on the original observations inherits
all certified Gaussian caps for every mean and label at once. The raw
decision is chosen before the row distribution and nominal cap. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

def CommonBallRule {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y]
    (d n : ℕ) (moment : Measure (V (d*3))→Prop) (family : Set (StudyDesign d)) (p₀ : family)
    (lo top δ η L e : ℝ) (κ : ShapeCode→Experiment.Rule (V (d*3)) Y) : Prop :=
  ∃ K : Experiment.Rule (Fin n→V (d*3)) Y,IsMarkovKernel K ∧
    ∀ (p : family), BoundedStudy p.val lo top →
    ∀ (P : Measure (V (d*3))) [IsProbabilityMeasure P], IsotropicRow P 0 → moment P →
    ∀ (μ : V (d*3)) (target : Y) (cap b : ℝ≥0∞),
      (∀j,let A := selectedFactor Subtype.val p₀ δ j
          RelativeShape p.val.factor A η →
          (κ j ∘ₘ physicalReference μ A.toContinuousLinearMap n) (Experiment.failure target cap)≤b) →
      (K ∘ₘ iidLaw (P.map (fun x => μ+p.val.factor x)) n) (Experiment.failure target cap)≤
        ENNReal.ofReal (exp e)*b+ENNReal.ofReal (exp (-2*L))+ENNReal.ofReal (exp (-5*L))

theorem common_poly_rule {d n : ℕ} (k₀ : Fin d) {L ν K lo top T₀ T e : ℝ}
    (H : UnknownPolyAt d n L ν K lo top T₀ T e)
    (hrows : covRows (polyBeta ν) (shapeMoment (2+ν) K top) T₀ L+centerRows (d*3) L≤n)
    {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (family : Set (StudyDesign d)) (p₀ : family) (κ : ShapeCode→Experiment.Rule (V (d*3)) Y) [∀j,IsMarkovKernel (κ j)] :
    let β := polyBeta ν
    let C := shapeMoment (2+ν) K top
    CommonBallRule d n (fun P => PolynomialRow P (2+ν) K) family p₀ lo top (covError β C T₀) (shapeSlack β C T₀ lo) L e κ := by
  let β := polyBeta ν
  let C := shapeMoment (2+ν) K top
  let r := covRows β C T₀ L
  let δ := covError β C T₀
  obtain ⟨compress,hcompress,hdis⟩ := poly_kernel (fun p : family => p.val) p₀ k₀ β C T₀ T L hrows
  let _ : IsMarkovKernel compress := hcompress
  refine ⟨selectedRule κ ∘ₖ compress,inferInstance,?_⟩
  intro p hshape P hP hc hp m target cap b hcal
  let Q := P.map (fun x => m+p.val.factor x)
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hh := H family p₀ p k₀ hshape P hc hp m
  have hM (j : ShapeCode) : IsProbabilityMeasure (polyByCode (fun p : family => p.val) p₀ Q n r δ T L j) := by
    unfold polyByCode;infer_instance
  exact raw_ball_at hh hM (iidLaw Q n) compress (hdis Q) κ target cap b hcal

theorem common_exp_rule {d n : ℕ} (k₀ : Fin d) {L K lo top T₀ e : ℝ}
    (H : UnknownExpAt d n L K lo top T₀ e)
    (hrows : covRows 1 (shapeMoment 4 (expFourth K) top) T₀ L≤n)
    {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (family : Set (StudyDesign d)) (p₀ : family) (κ : ShapeCode→Experiment.Rule (V (d*3)) Y) [∀j,IsMarkovKernel (κ j)] :
    let C := shapeMoment 4 (expFourth K) top
    CommonBallRule d n (fun P => ExponentialRow P K) family p₀ lo top (covError 1 C T₀) (shapeSlack 1 C T₀ lo) L e κ := by
  let C := shapeMoment 4 (expFourth K) top
  let r := covRows 1 C T₀ L
  let δ := covError 1 C T₀
  obtain ⟨compress,hcompress,hdis⟩ := exp_kernel (fun p : family => p.val) p₀ k₀ 1 C T₀ L hrows
  let _ : IsMarkovKernel compress := hcompress
  refine ⟨selectedRule κ ∘ₖ compress,inferInstance,?_⟩
  intro p hshape P hP hc hp m target cap b hcal
  let Q := P.map (fun x => m+p.val.factor x)
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hh := H family p₀ p k₀ hshape P hc hp m
  have hM (j : ShapeCode) : IsProbabilityMeasure (expByCode (fun p : family => p.val) p₀ Q n r δ L j) := by
    unfold expByCode;infer_instance
  exact raw_ball_at hh hM (iidLaw Q n) compress (hdis Q) κ target cap b hcal

end
end ConfidenceBalls.Raw
