module

public import ConfidenceBalls.RawSmoothing
public import ConfidenceBalls.GaussianIsotropic
public import Mathlib.MeasureTheory.Measure.Tilted

/-! The density of the randomized statistic after Gaussian smoothing.
Both the reference measure and the smoothed observation are genuine
probability laws. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

def bump {E : Type*} [NormedAddCommGroup E] (v : ℝ) (z x : E) :=
  exp (-‖z-x‖^2/(2*v))

def prefactor {d : ℕ} (v : ℝ) (z : V d) := exp (-(d:ℝ)*log v/2+‖z‖^2/2)

def smoothedLaw {d : ℕ} (P : Measure (V d)) (v : ℝ) :=
  (P.prod (stdGaussian (V d))).map (fun p => p.1+√v • p.2)

private theorem component_ratio {d : ℕ} (m : Fin d → ℝ) {v : ℝ≥0} (hv : 0<v) :
    (GaussianPower.law 0 1).withDensity (fun x => ENNReal.ofReal (exp (GaussianPower.total m v x))) =
      GaussianPower.law m v := by
  rw [← GaussianPower.withDensity_eq 0 one_ne_zero,← GaussianPower.withDensity_eq m hv.ne',← withDensity_mul]
  · congr 1
    funext x
    simp [GaussianPower.product_ratio m x hv,ENNReal.ofReal_mul (exp_pos _).le,mul_comm]
  all_goals fun_prop

theorem affine_density {d : ℕ} (m : V d) {v : ℝ≥0} (hv : 0<v) :
    (stdGaussian (V d)).withDensity (fun z => ENNReal.ofReal (prefactor v z*bump v z m)) =
      GaussianIsotropic.affine m (√(v:ℝ)) := by
  have h0 : (GaussianPower.law (0 : Fin d → ℝ) 1).map (WithLp.toLp 2)=stdGaussian (V d) :=
    map_pi_eq_stdGaussian
  have hsc (x : Fin d → ℝ) :
      prefactor v (WithLp.toLp 2 x)*bump v (WithLp.toLp 2 x) m=exp (GaussianPower.total m v x) := by
    rw [prefactor,bump,← exp_add]
    congr 1
    simp only [GaussianPower.total,GaussianPower.score,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div,
      EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
    ring
  ext A hA
  rw [withDensity_apply _ hA,← h0,setLIntegral_map hA (by unfold bump prefactor;fun_prop) (by fun_prop),
    ← GaussianIsotropic.product_law m,Measure.map_apply (by fun_prop) hA,← component_ratio (fun i => m i) hv,
    withDensity_apply _ (hA.preimage (by fun_prop))]
  exact lintegral_congr fun x => congrArg ENNReal.ofReal (hsc x)

/-- Relative density of the smoothed statistic with respect to the
standard Gaussian, at every center and for every positive smoothing
variance. -/
theorem smoothed_density {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] {v : ℝ≥0} (hv : 0<v) :
    (stdGaussian (V d)).withDensity (fun z => ENNReal.ofReal (prefactor v z*(∫ x, bump v z x ∂P))) =
      smoothedLaw P v := by
  let G := stdGaussian (V d)
  let F (z x : V d) := ENNReal.ofReal (prefactor v z*bump v z x)
  have hF : Measurable (Function.uncurry F) := by dsimp [F,Function.uncurry,bump,prefactor];fun_prop
  have hb (z : V d) : Integrable (bump v z) P := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (by unfold bump;fun_prop)
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,bump,abs_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hs (z : V d) : ENNReal.ofReal (prefactor v z*∫ x, bump v z x ∂P)=∫⁻ x, F z x ∂P := by
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal ((hb z).const_mul (prefactor v z))
      (ae_of_all _ fun x => mul_nonneg (show 0≤prefactor v z from (exp_pos _).le)
        (show 0≤bump v z x from (exp_pos _).le))
  ext A hA
  rw [withDensity_apply _ hA,smoothedLaw,Measure.map_apply (by fun_prop) hA,Measure.prod_apply (by measurability)]
  simp_rw [hs]
  rw [lintegral_lintegral_swap (μ := G.restrict A) (ν := P) hF.aemeasurable]
  apply lintegral_congr
  intro x
  have he := congrArg (fun Q : Measure (V d) => Q A) (affine_density x hv)
  rw [withDensity_apply _ hA,GaussianIsotropic.affine,Measure.map_apply (by fun_prop) hA] at he
  exact he

/-- Completion of squares for the inverse tilt of the same Gaussian
smoothing kernel. -/
theorem bump_tilt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℝ} (hv : 0<v) (z x h : E) :
    bump v z x = exp (-⟪z,h⟫+v*‖h‖^2/2)*exp ⟪x,h⟫*bump v (z-v • h) x := by
  rw [bump,bump,← exp_add,← exp_add]
  congr 1
  rw [show z-v • h-x=(z-x)-v • h by abel,norm_sub_sq_real (z-x),real_inner_smul_right,
    inner_sub_left,norm_smul,Real.norm_eq_abs,abs_of_pos hv,mul_pow]
  field_simp [hv.ne']
  ring

theorem integral_bump_tilt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure E) [IsProbabilityMeasure P]
    {v : ℝ} (hv : 0<v) (z h : E) (hint : Integrable (fun x => exp ⟪x,h⟫) P) :
    (∫ x, bump v z x ∂P)=exp (-⟪z,h⟫+v*‖h‖^2/2)*(∫ x, exp ⟪x,h⟫ ∂P)*
      (∫ x, bump v (z-v • h) x ∂P.tilted (fun y => ⟪y,h⟫)) := by
  let M := ∫ x, exp ⟪x,h⟫ ∂P
  have hM : 0<M := integral_exp_pos hint
  rw [integral_tilted,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [bump_tilt hv z x h,smul_eq_mul]
  change _ = _*M*(exp ⟪x,h⟫/M*_)
  field_simp [hM.ne']

end
end ConfidenceBalls.Raw
