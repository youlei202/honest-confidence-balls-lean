module

public import ConfidenceBalls.RawShapeFactors
public import ConfidenceBalls.RawShapeGrid
public import Mathlib.Logic.Equiv.Fin.Basic

/-! The three-study covariance model in stacked physical coordinates.
The defining covariance identity is bilinear and only repeats the study
block. The raw rows may have arbitrary higher-order dependence. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set TraceGaussian
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

def studyCoord {d : ℕ} (u : V (d*3)) (k : Fin d) (i : Fin 3) := u (finProdFinEquiv (k,i))

def studyBilinear {d : ℕ} (Γ : Matrix (Fin 3) (Fin 3) ℝ) (u v : V (d*3)) :=
  ∑ k,∑ i,∑ j,studyCoord u k i*Γ i j*studyCoord v k j

structure StudyDesign (d : ℕ) where
  covariance : Matrix (Fin 3) (Fin 3) ℝ
  factor : V (d*3)≃L[ℝ] V (d*3)
  replicated : ∀u v,⟪factor.toContinuousLinearMap.adjoint u,factor.toContinuousLinearMap.adjoint v⟫=
    studyBilinear covariance u v

def studyAxis {d : ℕ} (k : Fin d) (i : Fin 3) : V (d*3) := EuclideanSpace.single (finProdFinEquiv (k,i)) (1:ℝ)

theorem axes_bilinear {d : ℕ} (Γ : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin d) (i j : Fin 3) :
    studyBilinear Γ (studyAxis k i) (studyAxis k j)=Γ i j := by
  have he (r : Fin 3) (k' : Fin d) (a : Fin 3) :
      studyCoord (studyAxis k r) k' a=(if k'=k then (if a=r then 1 else 0) else 0) := by
    change Pi.single (M := fun _ => ℝ) (finProdFinEquiv (k,r)) (1:ℝ) (finProdFinEquiv (k',a))=_
    by_cases hk : k'=k <;> by_cases ha : a=r <;> simp [Pi.single_apply,Prod.ext_iff,hk,ha,eq_comm] <;> grind
  unfold studyBilinear
  simp_rw [he]
  simp [ite_mul,mul_ite,Finset.sum_ite_irrel]

theorem study_enclosure {d : ℕ} (p A : StudyDesign d) {lo ε : ℝ} (hlo : 0<lo) (hε : 0≤ε)
    (hbase : ∀u : Fin 3→ℝ,lo*(∑i,u i^2)≤quadratic p.covariance u)
    (hentry : ∀i j, |A.covariance i j-p.covariance i j|≤ε) : RelativeShape p.factor A.factor (3*ε/lo) := by
  intro u
  have h (k : Fin d) := relative_quadratic A.covariance p.covariance hlo hε hentry hbase (studyCoord u k)
  have hlo' := Finset.sum_le_sum (s := Finset.univ) (fun k _ => (h k).1)
  have hhi' := Finset.sum_le_sum (s := Finset.univ) (fun k _ => (h k).2)
  rw [← Finset.mul_sum] at hlo' hhi'
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,p.replicated,A.replicated]
  exact ⟨hlo',hhi'⟩

theorem standard_variance {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] {q K : ℝ}
    (hc : IsotropicRow P 0) (hp : PolynomialRow P q K) (hq : 2≤q) (m u : V d) (A : V d→L[ℝ] V d) :
    let Q := P.map (fun x => m+A x)
    MemLp (fun x : V d => ⟪x,u⟫) 2 Q ∧ variance (fun x : V d => ⟪x,u⟫) Q=‖A.adjoint u‖^2 := by
  let v := A.adjoint u
  let f (z : V d) := m+A z
  let g (x : V d) := ⟪x,v⟫
  let t (x : V d) := ⟪x,u⟫
  have hf : Measurable f := measurable_const.add A.measurable
  have hg : Measurable g := by dsimp [g];fun_prop
  have ht : Measurable t := by dsimp [t];fun_prop
  have hi := (poly_projection P (by linarith only [hq] : 0<q) hp v).1
  have hi' := integrable_norm_rpow_of_le hg.aestronglyMeasurable (by norm_num : (0:ℝ)≤2) (by linarith only [hq] : 0≤q) hq
    (by simpa only [Real.norm_eq_abs,g] using hi)
  have h₂ : MemLp g 2 P := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 (by simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hi')
  have he : t ∘ f=fun x => ⟪m,u⟫+g x := by funext x;dsimp [f,g,t,v];rw [inner_add_left,A.adjoint_inner_right]
  change MemLp t 2 (P.map f) ∧ variance t (P.map f)=_
  rw [memLp_map_measure_iff ht.aestronglyMeasurable hf.aemeasurable,variance_map ht.aemeasurable hf.aemeasurable,he,variance_const_add hg.aestronglyMeasurable,variance_eq_sub h₂]
  refine ⟨(memLp_const (⟪m,u⟫)).add h₂,?_⟩
  have hcenter := hc.centered v
  have heq : moment2 P v=‖v‖^2 := le_antisymm (by simpa only [add_zero,one_mul] using hc.upper v) (by simpa only [sub_zero,one_mul] using hc.lower v)
  change (∫ x,g x^2 ∂P)-(∫ x,g x ∂P)^2=_
  rw [show (∫ x,g x ∂P)=0 from hcenter]
  simpa only [g,v,moment2,zero_pow (by decide : 2≠0),sub_zero] using heq

theorem observed_study_covariance {d : ℕ} (P : Measure (V (d*3))) [IsProbabilityMeasure P] {q K : ℝ}
    (hc : IsotropicRow P 0) (hp : PolynomialRow P q K) (hq : 2≤q) (m : V (d*3)) (p : StudyDesign d)
    (k : Fin d) (i j : Fin 3) :
    let Q := P.map (fun x => m+p.factor x)
    covariance (fun x : V (d*3) => ⟪x,studyAxis k i⟫) (fun x => ⟪x,studyAxis k j⟫) Q=p.covariance i j := by
  let Q := P.map (fun x => m+p.factor x)
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let F := p.factor.toContinuousLinearMap
  let u := studyAxis k i
  let v := studyAxis k j
  have H (w : V (d*3)) := standard_variance P hc hp hq m w F
  have h := variance_fun_add ((H u).1) ((H v).1)
  have he : (fun x : V (d*3) => ⟪x,u⟫+⟪x,v⟫)=fun x => ⟪x,u+v⟫ := by funext x;exact (inner_add_right ..).symm
  rw [he,(H (u+v)).2,(H u).2,(H v).2,map_add,norm_add_sq_real] at h
  have hh := p.replicated u v
  rw [axes_bilinear] at hh
  change covariance (fun x : V (d*3) => ⟪x,u⟫) (fun x => ⟪x,v⟫) Q=_
  change ⟪F.adjoint u,F.adjoint v⟫=p.covariance i j at hh
  change ‖F.adjoint u‖^2+2*⟪F.adjoint u,F.adjoint v⟫+‖F.adjoint v‖^2=‖F.adjoint u‖^2+2*covariance (fun x : V (d*3) => ⟪x,u⟫) (fun x => ⟪x,v⟫) Q+‖F.adjoint v‖^2 at h
  linarith only [h,hh]

end
end ConfidenceBalls.Raw
