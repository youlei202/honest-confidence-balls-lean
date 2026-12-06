module

public import ConfidenceBalls.RawLinear
public import ConfidenceBalls.RawShapeTuning

/-! The covariance pilot acts directly on raw coordinates. Its required
directional moments follow from either standardized row class after
translation and an arbitrary bounded physical change of units. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

theorem ExponentialRow.fourth {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] {K : ℝ} (hP : ExponentialRow P K) :
    PolynomialRow P 4 (K^4*expMomentConstant 4) := by
  constructor
  intro u hu
  have H := absolute_moment P (hP.directions u hu) 4
  have he (x : V d) : |⟪x,u⟫|^(4:ℝ)=K^(4:ℕ)*|⟪x,u⟫/K|^(4:ℕ) := by
    rw [show (4:ℝ)=(4:ℕ) from rfl,Real.rpow_natCast,abs_div,abs_of_pos hP.positive,div_pow]
    field_simp [hP.positive.ne']
  simp_rw [he]
  refine ⟨H.1.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left H.2 (by positivity)

def coordDirection {d : ℕ} (e : Fin 3→V d) : ShapeDirections 3→V d
  | .inl i => e i
  | .inr (i,j) => e i+e j

theorem measured_projection {d : ℕ} (e : Fin 3→V d) (j : ShapeDirections 3) (z : V d) :
    studyDirection (fun i x => ⟪x,e i⟫) j z=⟪z,coordDirection e j⟫ := by
  rcases j with i|⟨i,j⟩
  · rfl
  · exact (inner_add_right ..).symm

theorem raw_projection_moments {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] {q K : ℝ} (hq : 2≤q) (hK : 0≤K)
    (hP : PolynomialRow P q K) (m : V d) (A : V d→L[ℝ] V d) (e : Fin 3→V d)
    {c : ℝ} (hA : ∀j, ‖A.adjoint (coordDirection e j)‖≤c) :
    let Q := P.map (fun x => m+A x)
    let X (i : Fin 3) (x : V d) := ⟪x,e i⟫
    let μ j := ⟪m,coordDirection e j⟫
    (∀ i,MemLp (X i) 2 Q) ∧ ∀ j,
      Integrable (fun x => |studyDirection X j x-μ j|^q) Q ∧
        ∫x,|studyDirection X j x-μ j|^q ∂Q≤c^q*K := by
  let f (z : V d) := m+A z
  have hf : Measurable f := measurable_const.add A.measurable
  let Q := P.map f
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let X (i : Fin 3) (x : V d) := ⟪x,e i⟫
  let μ (j : ShapeDirections 3) := ⟪m,coordDirection e j⟫
  have H (j : ShapeDirections 3) :
      Integrable (fun x => |studyDirection X j x-μ j|^q) Q ∧
        ∫x,|studyDirection X j x-μ j|^q ∂Q≤c^q*K := by
    let u := coordDirection e j
    have hg : Measurable (fun x : V d => |studyDirection X j x-μ j|^q) := by
      change Measurable (fun x : V d => |studyDirection (fun i x => ⟪x,e i⟫) j x-μ j|^q)
      simp_rw [measured_projection];fun_prop
    have hr (z : V d) : |studyDirection X j (f z)-μ j|^q=|⟪z,A.adjoint u⟫|^q := by
      change |studyDirection (fun i x => ⟪x,e i⟫) j (m+A z)-⟪m,u⟫|^q=_
      rw [measured_projection,inner_add_left,add_sub_cancel_left,← A.adjoint_inner_right]
    have Hp := poly_projection P (by linarith only [hq] : 0<q) hP (A.adjoint u)
    change Integrable _ (P.map f) ∧ ∫x, _ ∂P.map f≤_
    rw [integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable,integral_map hf.aemeasurable hg.aestronglyMeasurable]
    change Integrable (fun z => |studyDirection X j (f z)-μ j|^q) P ∧ _
    simp_rw [hr]
    exact ⟨Hp.1,Hp.2.trans (mul_le_mul_of_nonneg_right (rpow_le_rpow (norm_nonneg _) (hA j) (by linarith only [hq])) hK)⟩
  refine ⟨?_,H⟩
  intro i
  let g (x : V d) := X i x-μ (.inl i)
  have hg : Measurable g := by dsimp [g,X];fun_prop
  have hi := integrable_norm_rpow_of_le hg.aestronglyMeasurable (by norm_num : (0:ℝ)≤2) (by linarith only [hq] : 0≤q) hq
    (by simpa only [Real.norm_eq_abs,g,studyDirection] using (H (.inl i)).1)
  have h2 : MemLp g 2 Q := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 (by simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hi)
  have he : X i=fun x => g x+μ (.inl i) := by funext x;dsimp [g];abel
  change MemLp (X i) 2 Q
  rw [he]
  exact h2.add (memLp_const _)

theorem observed_shape {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] {q K β T L c : ℝ} (hβ : 0<β) (hβ' : β≤1)
    (hq : 2+2*β≤q) (hK : 0≤K) (hP : PolynomialRow P q K) (m : V d) (A : V d→L[ℝ] V d) (e : Fin 3→V d)
    (hA : ∀j,‖A.adjoint (coordDirection e j)‖≤c) (hT : 0<T) :
    let Q := P.map (fun x => m+A x)
    let X (i : Fin 3) (x : V d) := ⟪x,e i⟫
    let K' := c^q*K
    let M := covLength β K' T
    let k := covBlocks L
    pilotLaw (Q.prod Q) M k {z | ∃i j,covError β K' T < |shapePilot M k T X z i j-covariance (X i) (X j) Q|}≤ENNReal.ofReal (exp (-5*L)) := by
  let Q := P.map (fun x => m+A x)
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have H := raw_projection_moments P (by linarith only [hq,hβ] : 2≤q) hK hP m A e hA
  exact three_study_shape Q _ (fun i => by fun_prop) H.1 (fun j => ⟪m,coordDirection e j⟫) hβ hβ' hq hT (fun j => (H.2 j).1) (fun j => (H.2 j).2)

end
end ConfidenceBalls.Raw
