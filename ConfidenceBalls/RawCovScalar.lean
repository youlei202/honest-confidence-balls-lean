module

public import ConfidenceBalls.RawBlockMean

/-! Scalar covariance pilots can be based on nonnegative pair-difference
squares clipped at a fixed threshold. Only a (1+β)-moment of the square
is needed for exponentially small error after aggregation. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

noncomputable section

def truncateValue (T y : ℝ) := min y T

private theorem truncate_sq {y T β : ℝ} (hy : 0≤y) (hT : 0<T) (hβ : 0<β) (hβ' : β≤1) :
    (truncateValue T y)^2≤T^(1-β)*y^(1+β) := by
  rcases le_total y T with h|h
  · rw [truncateValue,min_eq_left h]
    rw [show y^2=y^(1-β)*y^(1+β) by
      by_cases hz : y=0
      · subst y
        rw [Real.zero_rpow (by linarith : 1+β≠0),mul_zero,zero_pow (by decide : 2≠0)]
      · rw [← rpow_add (lt_of_le_of_ne hy (Ne.symm hz)),show 1-β+(1+β)=2 by ring,rpow_two]]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow hy h (sub_nonneg.mpr hβ')) (rpow_nonneg hy _)
  · rw [truncateValue,min_eq_right h]
    have H := mul_le_mul_of_nonneg_left (rpow_le_rpow hT.le h (by linarith : 0≤1+β)) (rpow_nonneg hT.le (1-β))
    rwa [← rpow_add hT,show 1-β+(1+β)=2 by ring,rpow_two] at H

private theorem truncate_bias {y T β : ℝ} (hy : 0≤y) (hT : 0<T) (hβ : 0<β) :
    y-truncateValue T y≤T^(-β)*y^(1+β) := by
  rcases le_total y T with h|h
  · rw [truncateValue,min_eq_left h,sub_self]
    exact mul_nonneg (rpow_nonneg hT.le _) (rpow_nonneg hy _)
  · rw [truncateValue,min_eq_right h]
    have hh := mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hT h (neg_nonpos.mpr hβ.le)) (rpow_nonneg hy (1+β))
    rw [← rpow_add (hT.trans_le h),show -β+(1+β)=1 by ring,rpow_one] at hh
    linarith

/-- Finite-sample precision of the truncated median-of-means pilot. -/
theorem truncated_median {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0<m) (k : ℕ) {Y : Ω→ℝ} (hY : Measurable Y) (hY₀ : ∀x,0≤Y x)
    {β K T r : ℝ} (hβ : 0<β) (hβ' : β≤1) (hT : 0<T) (hr : 0<r)
    (hi : Integrable Y P) (hI : Integrable (fun x => (Y x)^(1+β)) P)
    (hM : ∫ x,(Y x)^(1+β) ∂P≤K) (hsize : 16*(T^(1-β)*K)≤(m:ℝ)*r^2) :
    pilotLaw P m k {x | r+T^(-β)*K < |medianMean m k (fun y => truncateValue T (Y y)) x-(∫ z,Y z ∂P)|} ≤
      ENNReal.ofReal (exp (-(k:ℝ))) := by
  let f (z : Ω) := truncateValue T (Y z)
  have hf : Measurable f := by dsimp [f,truncateValue];fun_prop
  have hf₀ (x : Ω) : 0≤f x := le_min (hY₀ x) hT.le
  have Hf : MemLp f 2 P := MemLp.of_bound hf.aestronglyMeasurable T (ae_of_all _ fun x => by
    change ‖f x‖≤T
    rw [Real.norm_eq_abs,abs_of_nonneg (hf₀ x)]
    exact min_le_right _ _)
  have hvar : variance f P≤T^(1-β)*K := by
    apply (variance_le_expectation_sq hf.aestronglyMeasurable).trans
    have H := integral_mono Hf.integrable_sq (hI.const_mul (T^(1-β))) (fun x => truncate_sq (hY₀ x) hT hβ hβ')
    rw [integral_const_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_left hM (rpow_nonneg hT.le _))
  have hxy : (∫ x,f x ∂P)≤∫ x,Y x ∂P := integral_mono (Hf.integrable one_le_two) hi (fun _ => min_le_left _ _)
  have hb : |(∫ x,f x ∂P)-(∫ x,Y x ∂P)|≤T^(-β)*K := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub,← integral_sub hi (Hf.integrable one_le_two)]
    have H := integral_mono (hi.sub (Hf.integrable one_le_two)) (hI.const_mul (T^(-β))) (fun x => truncate_bias (hY₀ x) hT hβ)
    rw [integral_const_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_left hM (rpow_nonneg hT.le _))
  have HH := medianMean_tail P hm k f Hf hr ((mul_le_mul_of_nonneg_left hvar (by norm_num : (0:ℝ)≤16)).trans hsize)
  apply (measure_mono _).trans HH
  intro x hx
  change r+T^(-β)*K < |medianMean m k f x-(∫ z,Y z ∂P)| at hx
  change r < |medianMean m k f x-(∫ z,f z ∂P)|
  have H := norm_add_le (medianMean m k f x-(∫ z,f z ∂P)) ((∫ z,f z ∂P)-(∫ z,Y z ∂P))
  rw [sub_add_sub_cancel] at H
  simp only [Real.norm_eq_abs] at H
  linarith only [hx,hb,H]

end
end ConfidenceBalls.Raw
