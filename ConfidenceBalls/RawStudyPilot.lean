module

public import ConfidenceBalls.RawStudyDesign

/-! A covariance code observed from raw paired rows picks an admissible
three-study design. Its relative accuracy is dimension-free under uniform
upper and lower bounds on the study covariance. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

theorem stacked_squares {d : ℕ} (u : V (d*3)) : ∑k,∑i,studyCoord u k i^2=‖u‖^2 := by
  let f (z : Fin d×Fin 3) := studyCoord u z.1 z.2^2
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑k,∑i, f (k,i))=_
  rw [← Fintype.sum_prod_type f]
  exact finProdFinEquiv.sum_comp (fun j => (u j)^2)

theorem study_axis_bound {d : ℕ} (p : StudyDesign d) (k : Fin d) {top : ℝ} (htop : 0≤top)
    (hu : ∀u : Fin 3→ℝ, quadratic p.covariance u≤top*(∑i,u i^2)) (j : ShapeDirections 3) :
    ‖p.factor.toContinuousLinearMap.adjoint (coordDirection (studyAxis k) j)‖≤2*(top+1) := by
  let u := coordDirection (studyAxis k) j
  have hn : ‖u‖≤2 := by
    rcases j with i|⟨i,j⟩
    · change ‖studyAxis k i‖≤2;simp [studyAxis]
    · change ‖studyAxis k i+studyAxis k j‖≤2
      exact (norm_add_le ..).trans (by simp [studyAxis];norm_num)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hu (studyCoord u k))
  rw [← Finset.mul_sum,stacked_squares] at h
  change studyBilinear p.covariance u u≤_ at h
  rw [← p.replicated,real_inner_self_eq_norm_sq] at h
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) htop
  change ‖p.factor.toContinuousLinearMap.adjoint u‖≤_
  nlinarith only [h,h₂,sq_nonneg (‖p.factor.toContinuousLinearMap.adjoint u‖-1)]

def observedCode {d : ℕ} (k₀ : Fin d) (β K T L : ℝ) :=
  fun x => shapeCode (covError β K T) (shapePilot (covLength β K T) (covBlocks L) T (fun i y => ⟪y,studyAxis k₀ i⟫) x)

theorem measurable_observedCode {d : ℕ} (k₀ : Fin d) (β K T L : ℝ) : Measurable (observedCode k₀ β K T L) :=
  (measurable_shapeCode _).comp (measurable_shapePilot _ _ _ (fun i => by fun_prop))

theorem good_study_pilot {d : ℕ} {S : Type*} (design : S→StudyDesign d) (p₀ p : S) (k₀ : Fin d)
    (P : Measure (V (d*3))) [IsProbabilityMeasure P] (m : V (d*3)) {q K β T L lo top : ℝ}
    (hβ : 0<β) (hβ' : β≤1) (hq : 2+2*β≤q) (hK : 0≤K) (hT : 0<T)
    (hc : IsotropicRow P 0) (hp : PolynomialRow P q K) (hlo : 0<lo) (htop : 0≤top)
    (hl : ∀u : Fin 3→ℝ, lo*(∑i,u i^2)≤quadratic (design p).covariance u)
    (hu : ∀u : Fin 3→ℝ,quadratic (design p).covariance u≤top*(∑i,u i^2)) :
    let Γ s := (design s).covariance
    let C := (2*(top+1))^q*K
    let δ := covError β C T
    let Q := P.map (fun x => m+(design p).factor x)
    let code := observedCode k₀ β C T L
    let picked (z : ShapeCode) := selectShape p₀ Γ δ z
    pilotLaw (Q.prod Q) (covLength β C T) (covBlocks L)
      {z | ¬RelativeShape (design p).factor (design (picked (code z))).factor (12*δ/lo)}≤ENNReal.ofReal (exp (-5*L)) := by
  let Γ (s : S) := (design s).covariance
  let C := (2*(top+1))^q*K
  let δ := covError β C T
  let Q := P.map (fun x => m+(design p).factor x)
  let F := (design p).factor
  let X (i : Fin 3) (z : V (d*3)) := ⟪z,studyAxis k₀ i⟫
  let M := covLength β C T
  let k := covBlocks L
  let J := shapePilot M k T X
  have hC : 0≤C := by dsimp [C];positivity
  have hδ : 0<δ := by dsimp [δ,covError];have := covConstant_nonneg β hC;positivity
  have HH := observed_shape (L := L) P hβ hβ' hq hK hp m F.toContinuousLinearMap (studyAxis k₀) (study_axis_bound (design p) k₀ htop hu) hT
  have hcov (i j : Fin 3) : covariance (X i) (X j) Q=Γ p i j :=
    observed_study_covariance P hc hp (by linarith only [hβ,hq]) m (design p) k₀ i j
  have hbad : pilotLaw (Q.prod Q) M k {z | ∃i j,δ < |J z i j-Γ p i j|}≤ENNReal.ofReal (exp (-5*L)) := by
    change pilotLaw (Q.prod Q) M k {z | ∃i j,δ < |J z i j-covariance (X i) (X j) Q|}≤_ at HH
    simpa only [hcov] using HH
  have H := grid_probability (pilotLaw (Q.prod Q) M k) p₀ p Γ J hδ hbad
  apply (measure_mono _).trans H
  intro z hz
  by_contra hn
  have he (i j) : |Γ (selectShape p₀ Γ δ (shapeCode δ (J z))) i j-Γ p i j|≤4*δ :=
    le_of_not_gt (fun h => hn ⟨i,j,h⟩)
  have hrel := study_enclosure (design p) (design (selectShape p₀ Γ δ (shapeCode δ (J z)))) hlo (by positivity : 0≤4*δ) hl he
  rw [show (3:ℝ)*(4*δ)/lo=12*δ/lo by ring] at hrel
  exact hz hrel

end
end ConfidenceBalls.Raw
