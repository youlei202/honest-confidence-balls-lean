module

public import ConfidenceBalls.TraceGaussian
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.CharacteristicFunction

/-! Removing Gaussian covariance decreases every squared-norm exponential
moment by an explicit trace factor. The comparison holds at every center,
even when the two covariance matrices have different eigenspaces. -/

@[expose] public section

namespace ConfidenceBalls.TraceGain

open MeasureTheory ProbabilityTheory Set Real Matrix TraceGaussian
open scoped ENNReal RealInnerProductSpace Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem independent_sum (m n : E ι) {C R : Matrix ι ι ℝ} (hC : C.PosSemidef) (hR : R.PosSemidef) :
    MeasurePreserving (fun p : E ι × E ι => p.1+p.2)
      ((multivariateGaussian m C).prod (multivariateGaussian n R)) (multivariateGaussian (m+n) (C+R)) := by
  refine ⟨by fun_prop,Measure.ext_of_charFun ?_⟩
  rw [charFun_map_add_prod_eq_mul]
  funext t
  simp only [Pi.mul_apply,charFun_multivariateGaussian hC,charFun_multivariateGaussian hR,
    charFun_multivariateGaussian (hC.add hR),inner_add_right,add_mulVec,dotProduct_add,
    Complex.ofReal_add,← Complex.exp_add]
  congr 1
  ring

theorem mean_normSq {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (m : E ι) :
    ∫ y, ‖y‖^2 ∂multivariateGaussian m C = ‖m‖^2+C.trace := by
  let μ := multivariateGaussian m C
  have he (i : ι) := measurePreserving_eval_multivariateGaussian (μ := m) hC (i := i)
  have hi (i : ι) : Integrable (fun y : E ι => (y i)^2) μ :=
    (he i).integrable_comp_of_integrable (g := fun w : ℝ => w^2) (IsGaussian.memLp_two_id (μ := gaussianReal (m i) (C i i).toNNReal)).integrable_sq
  have hcoord (i : ι) : ∫ y, (y i)^2 ∂μ = (m i)^2+C i i := by
    let ν := gaussianReal (m i) (C i i).toNNReal
    have h := variance_eq_sub (IsGaussian.memLp_two_id (μ := ν))
    rw [show Var[id;ν]=((C i i).toNNReal:ℝ) from variance_id_gaussianReal] at h
    change ((C i i).toNNReal:ℝ) = (∫ y, y^2 ∂ν)-(∫ y, y ∂ν)^2 at h
    rw [integral_id_gaussianReal,Real.coe_toNNReal _ hC.diag_nonneg] at h
    have hh : ∫ y, (y i)^2 ∂μ = ∫ y, y^2 ∂ν := by
      dsimp only [ν,μ]
      rw [← (he i).map_eq,integral_map (he i).measurable.aemeasurable (by fun_prop)]
    linarith
  change (∫ y, ‖y‖^2 ∂μ) = _
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [hcoord]
  rw [Finset.sum_add_distrib,Matrix.trace]
  rfl

private theorem jensen_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    ENNReal.ofReal (exp (∫ y, f y ∂μ)) ≤ ∫⁻ y, ENNReal.ofReal (exp (f y)) ∂μ := by
  by_cases h : Integrable (exp ∘ f) μ
  · have hj := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ (fun _ => Set.mem_univ _)) hi h
    change ENNReal.ofReal (exp _) ≤ ∫⁻ y, ENNReal.ofReal ((exp ∘ f) y) ∂μ
    rw [← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun y => exp_nonneg (f y))]
    exact ENNReal.ofReal_le_ofReal hj
  · have htop : (∫⁻ y, ENNReal.ofReal (exp (f y)) ∂μ)=⊤ := by
      apply not_ne_iff.mp
      intro hne
      exact h ((lintegral_ofReal_ne_top_iff_integrable (hf.exp.aestronglyMeasurable)
        (ae_of_all _ fun y => exp_nonneg (f y))).mp hne)
    rw [htop]
    exact le_top

def moment {ι : Type*} [Fintype ι] (μ : Measure (E ι)) (h : ℝ) :=
  ∫⁻ y, ENNReal.ofReal (exp (h*‖y‖^2)) ∂μ

/-- A noncommuting covariance comparison in exponential form. Applied at
zero displacement and an admissible tilt, this gives the corresponding
log-determinant inequality without a matrix differentiation argument. -/
theorem remove_covariance (m : E ι) {C R : Matrix ι ι ℝ} (hC : C.PosSemidef) (hR : R.PosSemidef) (h : ℝ) :
    ENNReal.ofReal (exp (h*R.trace))*moment (multivariateGaussian m C) h ≤
      moment (multivariateGaussian m (C+R)) h := by
  let μ := multivariateGaussian m C
  let ν := multivariateGaussian (0 : E ι) R
  let F (z : E ι) := ENNReal.ofReal (exp (h*‖z‖^2))
  have mF : Measurable F := by dsimp [F]; fun_prop
  have hm := independent_sum m (0 : E ι) hC hR
  rw [add_zero] at hm
  change ENNReal.ofReal (exp (h*R.trace))*(∫⁻ y, F y ∂μ) ≤ ∫⁻ y, F y ∂_
  rw [← hm.map_eq,lintegral_map mF hm.measurable,
    lintegral_prod _ (by fun_prop : Measurable (fun p : E ι × E ι => F (p.1+p.2))).aemeasurable,
    ← lintegral_const_mul _ mF]
  apply lintegral_mono
  intro x
  have he := TraceGaussian.translate (0 : E ι) x R
  rw [add_zero] at he
  change ENNReal.ofReal (exp (h*R.trace))*F x ≤ ∫⁻ y, F (x+y) ∂multivariateGaussian 0 R
  rw [← lintegral_map mF he.measurable,he.map_eq]
  have hi : Integrable (fun y : E ι => h*‖y‖^2) (multivariateGaussian x R) :=
    ((IsGaussian.memLp_two_id (μ := multivariateGaussian x R)).norm.integrable_sq).const_mul h
  have hj := jensen_exp (show Measurable (fun y : E ι => h*‖y‖^2) by fun_prop) hi
  rw [integral_const_mul,mean_normSq hR x,show h*(‖x‖^2+R.trace)=h*R.trace+h*‖x‖^2 by ring,
    exp_add, ENNReal.ofReal_mul (exp_nonneg _)] at hj
  exact hj

end
end ConfidenceBalls.TraceGain
