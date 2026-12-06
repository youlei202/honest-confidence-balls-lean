module

public import ConfidenceBalls.RawCommonRule

/-! Simultaneous width profiles on the iid sample, including the actual
minimax radius. Only the upper bound uses calibration at the pilot
covariance. The lower bound uses the Gaussian sufficient statistic at
each fixed true covariance. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

def BandAttained {S Θ I X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    (P : S→Measure X) (target : S→Y) (A : Set S) (H : Θ→I→Set S) (r : Θ→I→ℝ≥0∞) (δ : ℝ≥0∞) : Prop :=
  ∃ k : Experiment.Rule X Y, IsMarkovKernel k ∧ Experiment.valid P target k A ⊤ δ ∧
    ∀ q i,Experiment.valid P target k (H q i) (r q i) δ

theorem BandAttained.radius {S Θ I X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    {P : S→Measure X} {target : S→Y} {A : Set S} {H : Θ→I→Set S} {r : Θ→I→ℝ≥0∞} {δ : ℝ≥0∞}
    (h : BandAttained P target A H r δ) (q : Θ) (i : I) : Experiment.radius P target A (H q i) δ≤r q i := by
  obtain ⟨k,hk,hA,hH⟩ := h
  exact sInf_le ⟨k,hk,hA,hH q i⟩

/-- Gaussian performance at a fitted design, uniform over the nearby
true designs that could produce that fit. The index set can include
both labels and any collection of spheres or nested bias classes. -/
def GaussianBands {d : ℕ} (family : Set (StudyDesign d)) (n : ℕ) {Θ I : Type*}
    (μ : Θ→V (d*3)) (target : Θ→V d) (A : Set Θ) (H : family→I→Set Θ) (r : family→I→ℝ≥0∞)
    (η l : ℝ) : Prop :=
  ∀ q : family, ∃ k : Experiment.Rule (V (d*3)) (V d),IsMarkovKernel k ∧
    Experiment.valid (fun t => physicalReference (μ t) q.val.factor.toContinuousLinearMap n) target k A ⊤ (ENNReal.ofReal (exp (-l))) ∧
    ∀ p : family, RelativeShape p.val.factor q.val.factor η → ∀i,
      Experiment.valid (fun t => physicalReference (μ t) q.val.factor.toContinuousLinearMap n) target k (H p i) (r p i) (ENNReal.ofReal (exp (-l)))

/-- The covariance family, targets, shells, candidate profile and
candidate Gaussian rules are quantified after the sample calibration.
The attained rule uses neither the true covariance nor the row law. -/
def OriginalBands.{u,v} (d n : ℕ) (moment : Measure (V (d*3))→Prop) (lo top η L l : ℝ) : Prop :=
  ∀ (family : Set (StudyDesign d)) (_ : family), (∀p : family,BoundedStudy p.val lo top) →
  ∀ (Θ : Type u) (I : Type v) (μ : Θ→V (d*3)) (target : Θ→V d) (A : Set Θ) (H : family→I→Set Θ) (r : family→I→ℝ≥0∞),
    GaussianBands family n μ target A H r η l →
    BandAttained (rawModel moment (fun p : family => p.val.factor) μ n) (fun s => target s.2.1)
      {s | s.2.1∈A} (fun p i => {s | s.1=p ∧ s.2.1∈H p i}) r (ENNReal.ofReal (exp (-L)))

theorem original_bands {d n : ℕ} (moment : Measure (V (d*3))→Prop) {lo top δ η L l e : ℝ}
    (h : ∀ (family : Set (StudyDesign d)) (p₀ : family) (k : ShapeCode→Experiment.Rule (V (d*3)) (V d)),
      (∀j,IsMarkovKernel (k j)) → CommonBallRule d n moment family p₀ lo top δ η L e k)
    (hbudget : ENNReal.ofReal (exp e)*ENNReal.ofReal (exp (-l))+ENNReal.ofReal (exp (-2*L))+ENNReal.ofReal (exp (-5*L))≤
      ENNReal.ofReal (exp (-L))) : OriginalBands d n moment lo top η L l := by
  classical
  intro family p₀ hshape Θ I μ target A H r hG
  choose g hMarkov hcov hwidth using hG
  let q (j : ShapeCode) := selectShape p₀ (fun p : family => p.val.covariance) δ j
  let k (j : ShapeCode) := g (q j)
  obtain ⟨K,hK,hm⟩ := h family p₀ k (fun j => hMarkov (q j))
  refine ⟨K,hK,?_,?_⟩
  · rintro ⟨p,t,P⟩ ht
    let _ := P.probability
    exact (hm p (hshape p) P.law P.standardized P.regular (μ t) (target t) ⊤ _
      (fun j _ => hcov (q j) t ht)).trans hbudget
  · intro p i
    rintro ⟨p',t,P⟩ ⟨hpt,ht⟩
    change p'=p at hpt
    subst p'
    let _ := P.probability
    exact (hm p (hshape p) P.law P.standardized P.regular (μ t) (target t) (r p i) _
      (fun j hj => hwidth (q j) p hj i t ht)).trans hbudget

end
end ConfidenceBalls.Raw
