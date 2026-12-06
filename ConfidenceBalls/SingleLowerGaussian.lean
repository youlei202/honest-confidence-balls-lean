module

public import ConfidenceBalls.SingleLowerReflection
public import ConfidenceBalls.OneSource

/-! Equality of the diagnostic and response conditional representations
of the tilted Gaussian witness under an arbitrary positive definite Gram. -/

@[expose] public section

namespace ConfidenceBalls.SingleLower

open Set Metric MeasureTheory ProbabilityTheory Filter Real WithLp
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Two independent standard vectors, followed by a fixed scalar
two-by-two linear transformation acting on the two studies. -/
def mix (a b c d : ℝ) (z : E × E) : E × E := (a•z.1+b•z.2,c•z.1+d•z.2)

omit [FiniteDimensional ℝ E] in
@[fun_prop] theorem measurable_mix [SecondCountableTopology E] (a b c d : ℝ) :
    Measurable (@mix E _ _ a b c d) := by unfold mix; fun_prop

def gaussianPair (a b c d : ℝ) : Measure (E × E) :=
  ((stdGaussian E).prod (stdGaussian E)).map (mix a b c d)

instance (a b c d : ℝ) : IsProbabilityMeasure (gaussianPair (E := E) a b c d) := by
  unfold gaussianPair
  exact (Measure.isProbabilityMeasure_map_iff (measurable_mix a b c d).aemeasurable).mpr inferInstance

private theorem mix_charFun (a b c d : ℝ) (t : WithLp 2 (E × E)) :
    charFun ((gaussianPair a b c d).map (toLp 2)) t =
      charFun (stdGaussian E) (a•(ofLp t).1+c•(ofLp t).2) *
      charFun (stdGaussian E) (b•(ofLp t).1+d•(ofLp t).2) := by
  rw [charFun_apply,gaussianPair,← MeasurableEquiv.coe_toLp,integral_map_equiv,
    integral_map (measurable_mix _ _ _ _).aemeasurable (by fun_prop)]
  simp only [charFun_apply]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add]
  congr 3
  simp only [MeasurableEquiv.coe_toLp,prod_inner_apply,mix,inner_add_left,
    inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

/-- Two centered Gaussian pairs with the same three scalar covariances
have equal laws, including singular covariances. -/
theorem gaussianPair_eq {a b c d A B C D : ℝ}
    (h₁ : a^2+b^2=A^2+B^2) (h₂ : a*c+b*d=A*C+B*D) (h₃ : c^2+d^2=C^2+D^2) :
    gaussianPair (E := E) a b c d = gaussianPair A B C D := by
  apply (MeasurableEquiv.toLp 2 (E × E)).map_measurableEquiv_injective
  apply Measure.ext_of_charFun
  funext t
  simp only [MeasurableEquiv.coe_toLp, mix_charFun, charFun_stdGaussian,← Complex.exp_add]
  apply congrArg Complex.exp
  let u := (ofLp t).1
  let v := (ofLp t).2
  have sq (j k : ℝ) : ‖j•u+k•v‖^2 = j^2*‖u‖^2+2*(j*k)*⟪u,v⟫+k^2*‖v‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
      mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    ring
  have hr : ‖a•u+c•v‖^2 + ‖b•u+d•v‖^2 = ‖A•u+C•v‖^2 + ‖B•u+D•v‖^2 := by
    simp_rw [sq]
    linear_combination h₁*‖u‖^2 + 2*h₂*⟪u,v⟫ + h₃*‖v‖^2
  have hc := congrArg (fun y : ℝ => (y : ℂ)) hr
  push_cast at hc
  change -(_^2)/2 + -(_^2)/2 = -(_^2)/2 + -(_^2)/2
  linear_combination -hc/2

/-- A scaled centered Gaussian. Its parameter is a standard deviation. -/
def normalScale (s : ℝ) : Measure E := (stdGaussian E).map (s • ·)

instance (s : ℝ) : IsProbabilityMeasure (normalScale (E := E) s) := by
  unfold normalScale
  infer_instance

theorem normalScale_symmetric (s : ℝ) :
    MeasurePreserving (fun z : E => -z) (normalScale s) (normalScale s) := by
  refine ⟨measurable_neg,Measure.ext_of_charFun <| funext fun t => ?_⟩
  have hn : (fun z : E => -z) = ((-1:ℝ) • ·) := by funext z; simp
  rw [hn,charFun_map_smul,normalScale,charFun_map_smul,charFun_map_smul,charFun_stdGaussian,
    charFun_stdGaussian]
  simp

/-- Compose two independent scalar scales and the conditional-residual map. -/
theorem altRef_gaussianPair (s sd sg : ℝ) :
    altRef s (normalScale (E := E) sd) (normalScale sg) = gaussianPair (s*sd) sg sd 0 := by
  rw [altRef,normalScale,normalScale,Measure.map_prod_map (stdGaussian E) (stdGaussian E) (f := (sd • ·)) (g := (sg • ·)) (by fun_prop) (by fun_prop),
    Measure.map_map (measurable_residualPair s) (by fun_prop)]
  congr 1
  funext z
  simp [Prod.map,residualPair,mix,smul_smul]

/-- The factorisation by the external response has a central marginal of
variance y/τ and a conditional mean (z/y)V for the anchor. -/
def externalPair (s : ℝ) (z : E × E) : E × E :=
  let u := s•z.1+z.2
  (u,z.1-u)

omit [FiniteDimensional ℝ E] in
@[fun_prop] theorem measurable_externalPair [SecondCountableTopology E] (s : ℝ) :
  Measurable (@externalPair E _ _ s) := by unfold externalPair; fun_prop

def extRef (s : ℝ) (qV qH : Measure E) := (qV.prod qH).map (externalPair s)

theorem extRef_gaussianPair (s sv sh : ℝ) :
    extRef s (normalScale (E := E) sv) (normalScale sh) =
      gaussianPair (s*sv) sh ((1-s)*sv) (-sh) := by
  rw [extRef,normalScale,normalScale,Measure.map_prod_map (stdGaussian E) (stdGaussian E) (f := (sv • ·)) (g := (sh • ·)) (by fun_prop) (by fun_prop),
    Measure.map_map (measurable_externalPair s) (by fun_prop)]
  congr 1
  funext z
  simp [Prod.map,externalPair,mix,smul_smul,sub_mul,sub_smul,neg_smul]
  abel

theorem equal_tilt_factorizations {τ : ℝ} (hτ : 0 < τ) {S : OneSource.Gram} (hS : OneSource.PD S) :
    altRef (-OneSource.weight S) (normalScale (E := E) √(OneSource.diagnostic S/τ))
      (normalScale √(OneSource.value S/τ)) =
    extRef (S.z/S.y) (normalScale √(S.y/τ)) (normalScale √(OneSource.residual S/τ)) := by
  rw [altRef_gaussianPair,extRef_gaussianPair]
  have hD := OneSource.diagnostic_pos hS
  have hG := OneSource.value_pos hS
  have hd := Real.sq_sqrt (div_nonneg hD.le hτ.le)
  have hg := Real.sq_sqrt (div_nonneg hG.le hτ.le)
  have hy := Real.sq_sqrt (div_nonneg hS.1.le hτ.le)
  have hr := Real.sq_sqrt (div_nonneg hS.2.le hτ.le)
  apply gaussianPair_eq
  · simp only [mul_pow,neg_sq,hd,hg,hy,hr]
    unfold OneSource.weight OneSource.value OneSource.residual
    field_simp [hD.ne',hS.1.ne',hτ.ne']
    ring
  · rw [mul_zero,add_zero,show -OneSource.weight S * √(OneSource.diagnostic S/τ) * √(OneSource.diagnostic S/τ) =
       -OneSource.weight S * √(OneSource.diagnostic S/τ)^2 by ring,
      show S.z/S.y * √(S.y/τ) * ((1-S.z/S.y)* √(S.y/τ)) = (S.z/S.y)*(1-S.z/S.y)*√(S.y/τ)^2 by ring,
      show √(OneSource.residual S/τ)*(-√(OneSource.residual S/τ)) = -√(OneSource.residual S/τ)^2 by ring,
      hd,hy,hr]
    unfold OneSource.weight OneSource.residual
    field_simp [hD.ne',hS.1.ne',hτ.ne']
    ring
  · simp only [mul_pow,neg_sq,hd,hy,hr,zero_pow (by decide : 2≠0),add_zero]
    unfold OneSource.diagnostic OneSource.residual
    field_simp [hS.1.ne',hτ.ne']
    ring

end
end ConfidenceBalls.SingleLower
