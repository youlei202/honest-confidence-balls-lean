module

public import ConfidenceBalls.TracePriorDensity
public import ConfidenceBalls.SingleLowerGaussian

/-! Two factorizations of a joint Gaussian diagnostic experiment. Under
a Gaussian bias prior, observing the diagnostic leaves an independent
Gaussian residual in each original noise coordinate. -/

@[expose] public section

namespace ConfidenceBalls.TraceExperiment

open MeasureTheory ProbabilityTheory Matrix Real WithLp TraceGaussian
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairMap (a b c d : ι → ℝ) (z : E ι × E ι) : E ι × E ι :=
  (mat (diagonal a) z.1+mat (diagonal b) z.2,mat (diagonal c) z.1+mat (diagonal d) z.2)

private theorem pair_charFun (p q : Measure (E ι)) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (a b c d : ι → ℝ) (t : WithLp 2 (E ι × E ι)) :
    charFun (((p.prod q).map (pairMap a b c d)).map (toLp 2)) t =
      charFun p (mat (diagonal a) (ofLp t).1+mat (diagonal c) (ofLp t).2) *
      charFun q (mat (diagonal b) (ofLp t).1+mat (diagonal d) (ofLp t).2) := by
  rw [charFun_apply,← MeasurableEquiv.coe_toLp,integral_map_equiv,
    integral_map (show Measurable (pairMap a b c d) by unfold pairMap; fun_prop).aemeasurable (by fun_prop)]
  simp only [charFun_apply]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add]
  congr 3
  simp only [MeasurableEquiv.coe_toLp,prod_inner_apply,pairMap,inner_add_left,inner_add_right,
    inner_mat,diagonal_transpose]
  ring

private theorem diag_char (v : ι → ℝ) (hv : ∀ i, 0≤v i) (t : E ι) :
    charFun (multivariateGaussian 0 (diagonal v)) t = Complex.exp
      (((-(∑ i, v i*(t i)^2)/2:ℝ)):ℂ) := by
  rw [charFun_multivariateGaussian (Matrix.PosSemidef.diagonal hv)]
  simp only [inner_zero_right,Complex.ofReal_zero,zero_mul,zero_sub,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_ofNat,neg_div,mulVec_diagonal,dotProduct]
  congr 3
  apply congrArg ((↑) : ℝ → ℂ)
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Conditional decomposition of (Z,Z+b) for a standard noise Z and an
independent Gaussian bias b with variances vᵢ−1. The factorization on the
right has independent diagnostic and posterior residual. -/
theorem posterior_pair (v : ι → ℝ) (hv : ∀ i, 1≤v i) :
    ((multivariateGaussian 0 (1:Matrix ι ι ℝ)).prod
      (multivariateGaussian 0 (diagonal (fun i => v i-1)))).map
      (fun z : E ι × E ι => (z.1,z.1+z.2)) =
    ((multivariateGaussian 0 (diagonal v)).prod
      (multivariateGaussian 0 (diagonal (fun i => 1-(v i)⁻¹)))).map
      (fun z : E ι × E ι => (mat (diagonal (fun i => (v i)⁻¹)) z.1+z.2,z.1)) := by
  let w := fun i => (v i)⁻¹
  have hv0 i : 0 < v i := zero_lt_one.trans_le (hv i)
  have he1 : (fun z : E ι × E ι => (z.1,z.1+z.2))=pairMap 1 0 1 1 := by
    funext z
    simp [pairMap,mat_apply]
  have he2 : (fun z : E ι × E ι => (mat (diagonal w) z.1+z.2,z.1))=pairMap w 1 1 0 := by
    funext z
    simp [pairMap,mat_apply]
  rw [he1,he2]
  apply (MeasurableEquiv.toLp 2 (E ι × E ι)).map_measurableEquiv_injective
  apply Measure.ext_of_charFun
  funext t
  simp only [MeasurableEquiv.coe_toLp,pair_charFun]
  have hdiag : (1:Matrix ι ι ℝ)=diagonal (fun _ => 1) := diagonal_one.symm
  rw [hdiag,diag_char _ (fun _ => zero_le_one),diag_char _ (fun i => sub_nonneg.mpr (hv i)),
    diag_char _ (fun i => (hv0 i).le),diag_char _ (fun i => sub_nonneg.mpr (inv_le_one_of_one_le₀ (hv i)))]
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.ofReal_add,← Complex.ofReal_add]
  congr 2
  rw [show ∀ x y : ℝ, -x/2 + -y/2 = -(x+y)/2 by intros; ring,
    show ∀ x y : ℝ, -x/2 + -y/2 = -(x+y)/2 by intros; ring]
  congr 2
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [PiLp.add_apply,diag_action,Pi.one_apply,Pi.zero_apply,one_mul,zero_mul,zero_add,add_zero,w]
  field_simp [(hv0 i).ne']
  ring

end
end ConfidenceBalls.TraceExperiment
