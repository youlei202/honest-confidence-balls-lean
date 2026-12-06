module

public import ConfidenceBalls.RawAdaptiveDecision

/-! The code and the physical statistic as a single unknown-shape
experiment, at fixed sample size. Every model parameter and every
admissible covariance family are quantified after the tuning parameters. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

def polyBeta (ν : ℝ) := min 1 (ν/2)
def shapeMoment (q K top : ℝ) := (2*(top+1))^q*K
def expFourth (K : ℝ) := K^4*expMomentConstant 4
def shapeSlack (β C T lo : ℝ) := 12*covError β C T/lo

theorem polyBeta_bounds {ν : ℝ} (hν : 0<ν) : 0<polyBeta ν ∧ polyBeta ν≤1 ∧ 2+2*polyBeta ν≤2+ν ∧ 4+2/polyBeta ν≤10+11/ν := by
  dsimp [polyBeta]
  refine ⟨lt_min zero_lt_one (by positivity),min_le_left _ _,by linarith only [min_le_right (1:ℝ) (ν/2)],?_⟩
  rcases le_total (1:ℝ) (ν/2) with h|h
  · rw [min_eq_left h];linarith only [div_pos (by norm_num : (0:ℝ)<11) hν]
  · rw [min_eq_right h]
    field_simp [hν];linarith

def BoundedStudy {d : ℕ} (p : StudyDesign d) (lo top : ℝ) : Prop :=
  ∀u : Fin 3→ℝ,lo*(∑i,u i^2)≤quadratic p.covariance u ∧ quadratic p.covariance u≤top*(∑i,u i^2)

def UnknownPolyAt (d n : ℕ) (L ν K lo top T₀ T e : ℝ) : Prop :=
  let β := polyBeta ν
  let C := shapeMoment (2+ν) K top
  let δ := covError β C T₀
  let η := shapeSlack β C T₀ lo
  let r := covRows β C T₀ L
  ∀ (family : Set (StudyDesign d)) (p₀ p : family) (k₀ : Fin d), BoundedStudy p.val lo top →
    ∀ (P : Measure (V (d*3))) [IsProbabilityMeasure P], IsotropicRow P 0 → PolynomialRow P (2+ν) K →
    ∀ m : V (d*3), let Q := P.map (fun x => m+p.val.factor x)
      PilotComparison (pilotCodeLaw Q k₀ β C T₀ L) (polyByCode Subtype.val p₀ Q n r δ T L) m p.val.factor
        (selectedFactor Subtype.val p₀ δ) n L η e

def UnknownExpAt (d n : ℕ) (L K lo top T₀ e : ℝ) : Prop :=
  let C := shapeMoment 4 (expFourth K) top
  let δ := covError 1 C T₀
  let η := shapeSlack 1 C T₀ lo
  let r := covRows 1 C T₀ L
  ∀ (family : Set (StudyDesign d)) (p₀ p : family) (k₀ : Fin d), BoundedStudy p.val lo top →
    ∀ (P : Measure (V (d*3))) [IsProbabilityMeasure P], IsotropicRow P 0 → ExponentialRow P K →
    ∀ m : V (d*3), let Q := P.map (fun x => m+p.val.factor x)
      PilotComparison (pilotCodeLaw Q k₀ 1 C T₀ L) (expByCode Subtype.val p₀ Q n r δ L) m p.val.factor
        (selectedFactor Subtype.val p₀ δ) n L η e

theorem shapeSlack_nonneg {β C T lo : ℝ} (hC : 0≤C) (hT : 0<T) (hl : 0<lo) : 0≤shapeSlack β C T lo := by
  unfold shapeSlack covError
  have hh := covConstant_nonneg β hC
  positivity

theorem unknown_poly_at {d n : ℕ} {L ν K lo top T₀ T e : ℝ} (hν : 0<ν) (hK : 0≤K) (hlo : 0<lo) (htop : 0≤top) (hT : 0<T₀)
    (hη' : shapeSlack (polyBeta ν) (shapeMoment (2+ν) K top) T₀ lo≤1/2)
    (H : ObservedPolynomial (d*3) n (covRows (polyBeta ν) (shapeMoment (2+ν) K top) T₀ L) L
      (2*shapeSlack (polyBeta ν) (shapeMoment (2+ν) K top) T₀ lo) ν (2^(2+ν)*K) T e) :
    UnknownPolyAt d n L ν K lo top T₀ T e := by
  obtain ⟨hb,hb',hq,_⟩ := polyBeta_bounds hν
  have hC : 0≤shapeMoment (2+ν) K top := by unfold shapeMoment;positivity
  have hη := shapeSlack_nonneg (β := polyBeta ν) hC hT hlo
  unfold UnknownPolyAt
  dsimp only
  intro family p₀ p k₀ hbnd P hP hc hp m
  constructor
  · exact pilot_code_bad (fun t : family => t.val) p₀ p k₀ P m hb hb' hq hK hT hc hp hlo htop (fun u => (hbnd u).1) (fun u => (hbnd u).2)
  · intro j hj E hE
    exact conditional_poly_shape hη hη' hν hK H P hc hp m p.val.factor _ hj hE

theorem unknown_exp_at {d n : ℕ} {L K lo top T₀ e : ℝ} (hlo : 0<lo) (htop : 0≤top) (hT : 0<T₀)
    (hη' : shapeSlack 1 (shapeMoment 4 (expFourth K) top) T₀ lo≤1/2)
    (H : ObservedExponential (d*3) n (covRows 1 (shapeMoment 4 (expFourth K) top) T₀ L) L
      (2*shapeSlack 1 (shapeMoment 4 (expFourth K) top) T₀ lo) (K*2) e) :
    UnknownExpAt d n L K lo top T₀ e := by
  have hK : 0≤expFourth K := by unfold expFourth expMomentConstant;positivity
  have hC : 0≤shapeMoment 4 (expFourth K) top := by unfold shapeMoment;positivity
  have hη := shapeSlack_nonneg (β := 1) hC hT hlo
  unfold UnknownExpAt
  dsimp only
  intro family p₀ p k₀ hbnd P hP hc hp m
  constructor
  · exact pilot_code_bad (fun t : family => t.val) p₀ p k₀ P m zero_lt_one le_rfl (by norm_num : (2:ℝ)+2*1≤4) hK hT hc (hp.fourth P) hlo htop (fun u => (hbnd u).1) (fun u => (hbnd u).2)
  · intro j hj E hE
    exact conditional_exp_shape hη hη' H P hc hp m p.val.factor _ hj hE

end
end ConfidenceBalls.Raw
