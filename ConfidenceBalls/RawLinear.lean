module

public import ConfidenceBalls.RawClipping
public import ConfidenceBalls.RawExpRow
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A whitening matrix chosen on independent pilot rows may distort the
standardized covariance slightly. Under a quadratic bound on its adjoint,
all three raw-row hypotheses remain uniform. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

def NearIsometry {d : ℕ} (A : V d→L[ℝ] V d) (η : ℝ) : Prop :=
  ∀u : V d, (1-η)*‖u‖^2≤‖A.adjoint u‖^2 ∧ ‖A.adjoint u‖^2≤(1+η)*‖u‖^2

theorem isotropic_map {d : ℕ} (P : Measure (V d)) (hP : IsotropicRow P 0) (A : V d→L[ℝ] V d)
    {η : ℝ} (hA : NearIsometry A η) : IsotropicRow (P.map A) η := by
  have H (u : V d) : moment2 (P.map A) u=‖A.adjoint u‖^2 := by
    have hu := hP.upper (A.adjoint u)
    have hl := hP.lower (A.adjoint u)
    simp only [add_zero,sub_zero,one_mul] at hu hl
    rw [moment2,integral_map A.measurable.aemeasurable (by fun_prop)]
    simp_rw [← A.adjoint_inner_right]
    exact hu.antisymm hl
  refine ⟨?_,fun u => (H u) ▸ (hA u).1,fun u => (H u) ▸ (hA u).2⟩
  intro u
  rw [integral_map A.measurable.aemeasurable (by fun_prop)]
  simp_rw [← A.adjoint_inner_right]
  exact hP.centered _

theorem poly_projection {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {q K : ℝ} (hq : 0<q) (hP : PolynomialRow P q K) (u : V d) :
    Integrable (fun x => |⟪x,u⟫|^q) P ∧ ∫x,|⟪x,u⟫|^q ∂P≤‖u‖^q*K := by
  by_cases hu : u=0
  · subst u;simp [zero_rpow hq.ne']
  let v := ‖u‖⁻¹ • u
  have hnorm := norm_pos_iff.mpr hu
  have hv : ‖v‖=1 := by rw [show v=‖u‖⁻¹ • u from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnorm),inv_mul_cancel₀ hnorm.ne']
  have huv : ‖u‖ • v=u := by simp [v,smul_smul,hnorm.ne']
  have hid (x : V d) : |⟪x,u⟫|^q=‖u‖^q*|⟪x,v⟫|^q := by
    conv_lhs => rw [← huv,real_inner_smul_right,abs_mul,abs_of_nonneg (norm_nonneg u),mul_rpow (norm_nonneg _) (abs_nonneg _)]
  obtain ⟨hi,hM⟩ := hP.directions v hv
  simp_rw [hid]
  exact ⟨hi.const_mul _,(integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hM (rpow_nonneg (norm_nonneg _) _))⟩

theorem poly_map {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] {q K c : ℝ}
    (hq : 0<q) (hK : 0≤K) (hP : PolynomialRow P q K) (A : V d→L[ℝ] V d)
    (hA : ∀u : V d, ‖u‖=1 → ‖A.adjoint u‖≤c) : PolynomialRow (P.map A) q (c^q*K) := by
  constructor
  intro u hu
  have H := poly_projection P hq hP (A.adjoint u)
  have he (x : V d) := A.adjoint_inner_right x u
  have hf : Measurable (fun x : V d => |⟪x,u⟫|^q) := by fun_prop
  rw [integrable_map_measure hf.aestronglyMeasurable A.measurable.aemeasurable,integral_map A.measurable.aemeasurable hf.aestronglyMeasurable]
  change Integrable (fun x : V d => |⟪A x,u⟫|^q) P ∧ _
  simp_rw [← he]
  exact ⟨H.1,H.2.trans (mul_le_mul_of_nonneg_right (rpow_le_rpow (norm_nonneg _) (hA u hu) hq.le) hK)⟩

theorem exponential_map {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] {K c : ℝ}
    (hc : 0<c) (hP : ExponentialRow P K) (A : V d→L[ℝ] V d)
    (hA : ∀u : V d, ‖u‖=1 → ‖A.adjoint u‖≤c) : ExponentialRow (P.map A) (K*c) := by
  refine ⟨mul_pos hP.positive hc,?_⟩
  intro u hu
  let v := A.adjoint u
  have he (x : V d) : ⟪A x,u⟫=⟪x,v⟫ := (A.adjoint_inner_right x u).symm
  have hf : Measurable (fun x : V d => ⟪x,u⟫/(K*c)) := by fun_prop
  have hF : Measurable (fun x : V d => exp |⟪x,u⟫/(K*c)|) := by fun_prop
  refine ⟨hf,?_,?_⟩ <;> first | rw [integrable_map_measure hF.aestronglyMeasurable A.measurable.aemeasurable] | rw [integral_map A.measurable.aemeasurable hF.aestronglyMeasurable]
  all_goals
    have H := hP.scaled v
    have hdom (x : V d) : exp |⟪A x,u⟫/(K*c)|≤exp |scaledProjection K v x| := by
      by_cases hv : v=0
      · simp [he,scaledProjection,hv]
      · have hv' := norm_pos_iff.mpr hv
        rw [he,scaledProjection,abs_div,abs_div,abs_of_pos (mul_pos hP.positive hc),abs_of_pos (mul_pos hP.positive hv')]
        exact exp_le_exp.mpr (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hP.positive hv') (mul_le_mul_of_nonneg_left (hA u hu) hP.positive.le))
    have hi : Integrable (fun x : V d => exp |⟪A x,u⟫/(K*c)|) P := H.integrable.mono' ((hF.comp A.measurable).aestronglyMeasurable)
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs,abs_of_pos (exp_pos _)] using hdom x)
    first | exact hi | exact (integral_mono hi H.integrable hdom).trans H.bound

end
end ConfidenceBalls.Raw
