module

public import ConfidenceBalls.GaussianNorm
public import Mathlib.Probability.Independence.Basic

/-! The observed difference in the two-study Gaussian experiment. Variances
may differ. The exact law and bound hold for every translation and every
bias vector, with no restriction on its direction or length. -/

@[expose] public section

namespace ConfidenceBalls.StudyDifference

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

noncomputable section

def row (θ b : ℝ) (s t : ℝ≥0) : Measure (ℝ × ℝ) :=
  (gaussianReal θ s).prod (gaussianReal (θ+b) t)

theorem row_difference (θ b : ℝ) (s t : ℝ≥0) :
    (row θ b s t).map (fun p => p.2-p.1) = gaussianReal b (s+t) := by
  let μ := gaussianReal θ s
  let ν := gaussianReal (θ+b) t
  have hx : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ (μ.prod ν) :=
    ⟨measurable_fst.aemeasurable, (measurePreserving_fst (μ := μ) (ν := ν)).map_eq⟩
  have hy : HasLaw (Prod.snd : ℝ × ℝ → ℝ) ν (μ.prod ν) :=
    ⟨measurable_snd.aemeasurable, (measurePreserving_snd (μ := μ) (ν := ν)).map_eq⟩
  have hxy : IndepFun (fun p : ℝ × ℝ => -p.1) Prod.snd (μ.prod ν) :=
    indepFun_prod (X := fun x : ℝ => -x) (Y := id) (by fun_prop) measurable_id
  have he := gaussianReal_add_gaussianReal_of_indepFun hxy (gaussianReal_neg hx) hy
  convert he using 1
  · congr 1
    ext x
    change x.2-x.1 = -x.1+x.2
    ring
  · congr 1
    ring

variable {ι : Type*} [Fintype ι]

def experiment (θ b : ι → ℝ) (s t : ℝ≥0) : Measure (ι → ℝ × ℝ) :=
  Measure.pi (fun i => row (θ i) (b i) s t)

def contrast (s t : ℝ≥0) (p : ι → ℝ × ℝ) (i : ι) := ((p i).2-(p i).1)/√((s:ℝ)+t)

theorem diagnostic_law (θ b : ι → ℝ) {s t : ℝ≥0} (hs : 0 < (s:ℝ)+t) :
    MeasurePreserving (contrast s t) (experiment θ b s t)
      (GaussianNorm.law (fun i => b i/√((s:ℝ)+t))) := by
  refine measurePreserving_pi (fun i => row (θ i) (b i) s t)
    (fun i => gaussianReal (b i/√((s:ℝ)+t)) 1)
    (f := fun _ p => (p.2-p.1)/√((s:ℝ)+t)) ?_
  intro i
  refine ⟨by fun_prop, ?_⟩
  have hrow : HasLaw (fun p : ℝ × ℝ => p.2-p.1) (gaussianReal (b i) (s+t))
      (row (θ i) (b i) s t) := ⟨by fun_prop, row_difference _ _ _ _⟩
  have h := (gaussianReal_div_const hrow (√((s:ℝ)+t))).map_eq
  have hv' : (s+t) / (NNReal.mk ((√((s:ℝ)+t))^2) (sq_nonneg _)) = 1 := by
    apply NNReal.eq
    simp [Real.sq_sqrt hs.le, ne_of_gt hs]
  simpa only [hv'] using h

theorem normSq_rescale (b : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    GaussianNorm.normSq (fun i => b i/√c) = GaussianNorm.normSq b/c := by
  simp [GaussianNorm.normSq,div_pow,sq_sqrt hc.le,Finset.sum_div]

/-- Observable Gaussian diagnostic bound in the original variance units.
Taking both variances equal to 1/n gives the factor 2 and displacement
n‖b‖²/(2L) in the scalar bias profile. -/
theorem observed_tail [Nonempty ι] (θ b : ι → ℝ) {s t : ℝ≥0} {L u : ℝ}
    (hs : 0 < (s:ℝ)+t) (hL : 0 < L) (hu : 0 < u) :
    let a := (Fintype.card ι : ℝ)/L
    let v := (s:ℝ)+t
    (experiment θ b s t).real {p | v*L*Radial.upperRadius a (GaussianNorm.normSq b/v/L) u ≤
      GaussianNorm.normSq (fun i => (p i).2-(p i).1)} ≤ exp (-L*u) := by
  let m := fun i => b i/√((s:ℝ)+t)
  let a := (Fintype.card ι : ℝ)/L
  let q := Radial.upperRadius a (GaussianNorm.normSq m/L) u
  have hlaw := diagnostic_law θ b hs
  have hprob := GaussianNorm.upper_tail m hL hu
  change (GaussianNorm.law m).real {x | L*q ≤ GaussianNorm.normSq x} ≤ _ at hprob
  have hset : MeasurableSet {x : ι → ℝ | L*q ≤ GaussianNorm.normSq x} := by
    unfold GaussianNorm.normSq
    exact measurableSet_le measurable_const (by fun_prop)
  rw [← hlaw.map_eq, map_measureReal_apply hlaw.measurable hset] at hprob
  convert hprob using 2
  ext p
  change _ ≤ _ ↔ L*q ≤ GaussianNorm.normSq (contrast s t p)
  unfold contrast q a m
  rw [normSq_rescale _ hs, normSq_rescale _ hs, le_div_iff₀ hs]
  ring_nf

end
end ConfidenceBalls.StudyDifference
