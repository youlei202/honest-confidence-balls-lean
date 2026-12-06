module

public import ConfidenceBalls.SingleUpperMoments
public import ConfidenceBalls.StudyDifference
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Conditional rotation of the trusted error. The distribution of its
projected square and perpendicular square is constant in the auxiliary
error outside a null set. All vector laws are the actual Gaussian laws. -/

@[expose] public section

namespace ConfidenceBalls.SingleUpper

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin k)

def normal {k : ℕ} (b : Vec k) : Measure (Vec k) :=
  (GaussianNorm.law (fun i => b i)).map (WithLp.toLp 2)

instance {k : ℕ} (b : Vec k) : IsProbabilityMeasure (normal b) := by
  refine ⟨?_⟩
  rw [normal,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]

theorem normal_zero (k : ℕ) : normal (0 : Vec k) = stdGaussian (Vec k) :=
  map_pi_eq_stdGaussian

theorem normal_norm_moment {k : ℕ} [NeZero k] (b : Vec k) {L h : ℝ} (hL : 0 < L)
    (hh : 0 < h) (hh' : h < 1) :
    ∫⁻ v, ENNReal.ofReal (exp (h*(L*OneSource.oneSide (k/L) (‖v‖^2/L)))) ∂normal b ≤
      ENNReal.ofReal (2/(1-h)) := by
  rw [normal, lintegral_map (by fun_prop (disch := assumption)) (by fun_prop)]
  have he (v : Fin k → ℝ) : ‖WithLp.toLp 2 v‖^2 = GaussianNorm.normSq v := by
    simp [EuclideanSpace.real_norm_sq_eq,GaussianNorm.normSq]
  simp_rw [he]
  apply exponential_of_tail _ (measurable_const.mul ((measurable_oneSide _).comp
    ((by unfold GaussianNorm.normSq; fun_prop : Measurable (@GaussianNorm.normSq (Fin k) _)).div_const _)))
    _ hh hh'
  intro s hs
  simpa using oneSide_tail (fun i => b i) hL hs

theorem normal_ae_ne_zero {k : ℕ} [NeZero k] (b : Vec k) :
    ∀ᵐ v ∂normal b, v ≠ 0 := by
  rw [normal, ae_map_iff (by fun_prop) (by exact isClosed_singleton.measurableSet.compl)]
  let _ : NullSingletonClass (gaussianReal (b 0) 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h := Measure.ae_eval_ne (fun i => gaussianReal (b i) 1) (0 : Fin k) 0
  filter_upwards [h] with x hx
  intro he
  exact hx (congrArg (fun w : Vec k => w 0) he)

def projectionSquare {k : ℕ} (x v : Vec k) : ℝ := ⟪x,v⟫^2/‖v‖^2
def pivots {k : ℕ} (x v : Vec k) : ℝ × ℝ :=
  (projectionSquare x v, ‖x‖^2-projectionSquare x v)

theorem measurable_pivots {k : ℕ} :
    Measurable (fun p : Vec k × Vec k => pivots p.1 p.2) := by
  unfold pivots projectionSquare
  fun_prop

def splitLaw (k : ℕ) : Measure (ℝ × (Fin k → ℝ)) :=
  (gaussianReal 0 1).prod (GaussianNorm.law (0 : Fin k → ℝ))

def splitSquares {k : ℕ} (p : ℝ × (Fin k → ℝ)) : ℝ × ℝ :=
  (p.1^2, GaussianNorm.normSq p.2)

private def coordSquares {k : ℕ} (x : Vec (k+1)) : ℝ × ℝ :=
  ((x 0)^2, ∑ i : Fin k, (x i.succ)^2)

private theorem measurable_coordSquares (k : ℕ) : Measurable (@coordSquares k) := by
  unfold coordSquares
  fun_prop

theorem measurable_splitSquares (k : ℕ) : Measurable (@splitSquares k) := by
  unfold splitSquares GaussianNorm.normSq
  fun_prop

private theorem fixed_axis_law (k : ℕ) :
    (stdGaussian (Vec (k+1))).map coordSquares = (splitLaw k).map splitSquares := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have he : MeasurePreserving e (GaussianNorm.law (0 : Fin (k+1) → ℝ)) (splitLaw k) :=
    measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) 0
  rw [← normal_zero, normal, ← he.map_eq, Measure.map_map (measurable_coordSquares _) (by fun_prop),
    Measure.map_map (measurable_splitSquares _) e.measurable]
  congr 1

/-- At every nonzero auxiliary vector, orthogonal invariance maps the two
observed squared components to a one-coordinate and a k-coordinate Gaussian square. -/
theorem conditional_pivots {k : ℕ} (v : Vec (k+1)) (hv : v ≠ 0) :
    (stdGaussian (Vec (k+1))).map (fun x => pivots x v) = (splitLaw k).map splitSquares := by
  let w : Vec (k+1) := EuclideanSpace.single 0 ‖v‖
  have hw : ‖v‖=‖w‖ := by dsimp [w,EuclideanSpace.single]; simp
  let e := (ℝ ∙ (v-w))ᗮ.reflection
  have ev : e v=w := Submodule.reflection_sub hw
  have hip (x : Vec (k+1)) : projectionSquare x v = (e x 0)^2 := by
    have h := e.inner_map_map x v
    rw [ev] at h
    change ⟪e x, EuclideanSpace.single 0 ‖v‖⟫ = ⟪x,v⟫ at h
    rw [EuclideanSpace.inner_single_right] at h
    simp only [starRingEnd_apply, star_trivial] at h
    rw [projectionSquare,← h,mul_pow]
    field_simp [norm_ne_zero_iff.mpr hv]
  have hfun : (fun x => pivots x v) = coordSquares ∘ e := by
    funext x
    apply Prod.ext
    · exact hip x
    · change ‖x‖^2-projectionSquare x v = ∑ i : Fin k, ((e x) i.succ)^2
      rw [hip,← e.norm_map x, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
      simp
  rw [hfun, ← Measure.map_map (measurable_coordSquares _) e.continuous.measurable,
    stdGaussian_map e, fixed_axis_law]

theorem perpendicular_positive {k : ℕ} [NeZero k] (v : Vec (k+1)) (hv : v ≠ 0) :
    ∀ᵐ x ∂stdGaussian (Vec (k+1)), 0 < (pivots x v).2 := by
  have hzero := normal_ae_ne_zero (0 : Vec k)
  rw [normal,ae_map_iff (by fun_prop) (by exact isClosed_singleton.measurableSet.compl)] at hzero
  have hsq : ∀ᵐ p ∂splitLaw k, 0 < (splitSquares p).2 := by
    change ∀ᵐ p ∂(gaussianReal 0 1).prod (GaussianNorm.law (0 : Fin k → ℝ)), 0 < GaussianNorm.normSq p.2
    apply (measurePreserving_snd (μ := gaussianReal 0 1) (ν := GaussianNorm.law (0 : Fin k → ℝ))).quasiMeasurePreserving.tendsto_ae.eventually (p := fun y => 0 < GaussianNorm.normSq y)
    filter_upwards [hzero] with x hx
    exact (by simpa [EuclideanSpace.real_norm_sq_eq, GaussianNorm.normSq] using
      sq_pos_of_pos (norm_pos_iff.mpr hx))
  have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
  have h := (ae_map_iff (measurable_splitSquares k).aemeasurable hm).mpr hsq
  rw [← conditional_pivots v hv] at h
  have hm' : Measurable (fun x : Vec (k+1) => pivots x v) := by unfold pivots projectionSquare; fun_prop
  exact (ae_map_iff hm'.aemeasurable hm).mp h

theorem pair_moment {k : ℕ} [NeZero k] (v : Vec (k+1)) (hv : v ≠ 0)
    {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (hh' : h < 1) :
    ∫⁻ x, ENNReal.ofReal (exp (h*((pivots x v).1/2 + L*central (k/L) ((pivots x v).2/L))))
      ∂stdGaussian (Vec (k+1)) ≤ ENNReal.ofReal (2/(1-h))^2 := by
  let f (p : ℝ × ℝ) := ENNReal.ofReal (exp (h*(p.1/2 + L*central (k/L) (p.2/L))))
  have hf : Measurable f := by unfold f central; fun_prop
  have he : ∫⁻ x, f (pivots x v) ∂stdGaussian (Vec (k+1)) =
      ∫⁻ p, f (splitSquares p) ∂splitLaw k := by
    have hm : Measurable (fun x : Vec (k+1) => pivots x v) := by unfold pivots projectionSquare; fun_prop
    rw [← lintegral_map hf hm,
      conditional_pivots v hv, lintegral_map hf (measurable_splitSquares _)]
  change (∫⁻ x, f (pivots x v) ∂_) ≤ _
  rw [he]
  have hf' (p : ℝ × (Fin k → ℝ)) : f (splitSquares p) =
      ENNReal.ofReal (exp (h*(p.1^2/2))) *
        ENNReal.ofReal (exp (h*(L*central (k/L) (GaussianNorm.normSq p.2/L)))) := by
    simp only [f,splitSquares,mul_add,exp_add,ENNReal.ofReal_mul (exp_nonneg _)]
  simp_rw [hf']
  rw [splitLaw,lintegral_prod_mul (f := fun x : ℝ => ENNReal.ofReal (exp (h*(x^2/2))))
    (g := fun w : Fin k → ℝ => ENNReal.ofReal (exp (h*(L*central (k/L) (GaussianNorm.normSq w/L)))))
    (by fun_prop) (by unfold central GaussianNorm.normSq; fun_prop),pow_two]
  exact mul_le_mul' (exponential_of_tail _ (by fun_prop) (fun _ => normal_square_tail) hh hh')
    (exponential_of_tail _ (by unfold central GaussianNorm.normSq; fun_prop) (fun s hs => by
      simpa using central_tail (ι := Fin k) hL hs) hh hh')

end
end ConfidenceBalls.SingleUpper
