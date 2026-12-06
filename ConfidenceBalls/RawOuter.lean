module

public import ConfidenceBalls.RawDensity
public import ConfidenceBalls.SingleLowerTranslation

/-! A tail bound from directional Laplace transforms. Averaging over a
ball of test directions replaces a finite covering argument. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Metric Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

private theorem directional_patch {d : ℕ} (x : V d) {r R : ℝ} (hr : 0<r) (hR : 0<R)
    (hx : r≤‖x‖) :
    ∃ z : V d, ball z (R/4) ⊆ ball 0 R ∧
      ∀ y ∈ ball z (R/4), R*r/2≤⟪x,y⟫ := by
  let c := (3*R/4)/‖x‖
  let z := c • x
  have hn := hr.trans_le hx
  have hc : 0<c := by dsimp [c];positivity
  have he : c*‖x‖=3*R/4 := div_mul_cancel₀ _ hn.ne'
  have hz : ‖z‖=3*R/4 := by rw [show z=c • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hc,he]
  refine ⟨z,?_,?_⟩
  · intro y hy
    change dist y z<R/4 at hy
    rw [dist_eq_norm] at hy
    rw [mem_ball,dist_zero_right]
    have htri := norm_add_le (y-z) z
    rw [sub_add_cancel,hz] at htri
    linarith
  · intro y hy
    change dist y z <R/4 at hy
    rw [dist_eq_norm] at hy
    have hh := real_inner_le_norm x (z-y)
    rw [inner_sub_right,norm_sub_rev z y] at hh
    have hz' : ⟪x,z⟫=(3*R/4)*‖x‖ := by
      change ⟪x,c • x⟫=_
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,he]
    rw [hz'] at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_left hy.le hn.le,mul_le_mul_of_nonneg_left hx hR.le]

/-- At every dimension, control of the Laplace transform on a Euclidean
ball controls the probability that the observed vector has large norm.
All constants, including the cost in dimension, are explicit. -/
theorem directional_tail {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {r R : ℝ} (hr : 0<r) (hR : 0<R) (b : ℝ)
    (hm : ∀ h : V d, ‖h‖≤R → (∫⁻ x, ENNReal.ofReal (exp ⟪x,h⟫) ∂P) ≤ ENNReal.ofReal (exp b)) :
    P {x | r≤‖x‖} ≤ ENNReal.ofReal (exp (b+(d:ℝ)*log 4-R*r/2)) := by
  let μ : Measure (V d) := volume
  let B : Set (V d) := ball 0 R
  let A : Set (V d) := {x | r≤‖x‖}
  let f (x h : V d) := ENNReal.ofReal (exp ⟪x,h⟫)
  let c := ENNReal.ofReal (exp (R*r/2))
  let w := ENNReal.ofReal (((1:ℝ)/4)^d)
  have hc : c≠0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have hw : w≠0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hB : MeasurableSet B := measurableSet_ball
  have hQ : μ B≠0 := (measure_ball_pos _ _ hR).ne'
  have hQt : μ B≠⊤ := measure_ball_lt_top.ne
  have hA : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  have hlocal (x : V d) (hx : x∈A) : c*(w*μ B) ≤ ∫⁻ h in B, f x h ∂μ := by
    obtain ⟨z,hsub,hmin⟩ := directional_patch x hr hR hx
    have hvol : μ (ball z (R/4))=w*μ B := by
      rw [Measure.addHaar_ball_center μ z,show R/4=((1:ℝ)/4)*R by ring,
        Measure.addHaar_ball_mul_of_pos μ 0 (by norm_num : (0:ℝ)<1/4) R]
      rw [show Module.finrank ℝ (V d)=d from finrank_euclideanSpace_fin]
    rw [← hvol,← setLIntegral_const]
    apply (setLIntegral_mono' measurableSet_ball (fun y hy => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (hmin y hy)))).trans
    exact lintegral_mono_set hsub
  have H : c*(w*μ B)*P A ≤ ENNReal.ofReal (exp b)*μ B := by
    calc
      _ = ∫⁻ _ in A, c*(w*μ B) ∂P := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in A, (∫⁻ h in B, f x h ∂μ) ∂P := setLIntegral_mono' hA hlocal
      _ ≤ ∫⁻ x, (∫⁻ h in B, f x h ∂μ) ∂P := setLIntegral_le_lintegral _ _
      _ = ∫⁻ h in B, (∫⁻ x, f x h ∂P) ∂μ := lintegral_lintegral_swap (by dsimp [f,Function.uncurry];fun_prop)
      _ ≤ ∫⁻ _ in B, ENNReal.ofReal (exp b) ∂μ := setLIntegral_mono' hB (fun h hh =>
        hm h (le_of_lt (by simpa only [B,mem_ball,dist_zero_right] using hh)))
      _ = _ := setLIntegral_const _ _
  rw [show c*(w*μ B)*P A=(c*w*P A)*(μ B) by ring] at H
  have H' := (ENNReal.mul_le_mul_iff_left hQ hQt).mp H
  apply (ENNReal.mul_le_mul_iff_right (mul_ne_zero hc hw) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mp
  change c*w*P A≤c*w*_
  apply H'.trans_eq
  rw [show c*w*ENNReal.ofReal (exp (b+d*log 4-R*r/2))=
      ENNReal.ofReal (exp (R*r/2)*((1:ℝ)/4)^d*exp (b+d*log 4-R*r/2)) by
    dsimp [c,w];rw [← ENNReal.ofReal_mul (exp_nonneg _),← ENNReal.ofReal_mul (by positivity)]]
  congr 1
  have hw' : ((1:ℝ)/4)^d=exp (-(d:ℝ)*log 4) := by
    rw [neg_mul,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<4),one_div,inv_pow]
  rw [hw',← exp_add,← exp_add]
  congr 1
  ring

end
end ConfidenceBalls.Raw
