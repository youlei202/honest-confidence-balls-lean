module

public import ConfidenceBalls.Spectral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Two-sided noncentral Gaussian quadratic tail bounds. A deterministic
squared displacement can be added in the null space of the covariance. -/

@[expose] public section

namespace ConfidenceBalls.TraceTails

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

private theorem log_right {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    -log (1-t)-t ≤ t^2/(2*(1-t)) := by
  let f := fun x : ℝ => x^2/(2*(1-x))+x+log (1-x)
  have hd (x : ℝ) (hx : x<1) : HasDerivAt f (x^2/(2*(1-x)^2)) x := by
    have hne : 1-x≠0 := (sub_pos.mpr hx).ne'
    have h := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
    convert ((((hasDerivAt_id x).pow 2).div (h.const_mul 2) (show (2:ℝ)*(1-x)≠0 from mul_ne_zero (by norm_num) hne)).add
      (hasDerivAt_id x)).add (h.log hne) using 1
    · funext y
      rfl
    · dsimp
      field_simp [hne]
      ring
  have hm : MonotoneOn f (Iio 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iio _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · rw [interior_Iio]
      intro x hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Iio]
      intro x hx
      rw [(hd x hx).deriv]
      positivity
  have h := hm (show (0:ℝ)∈Iio 1 by norm_num) ht' ht
  simp only [f,sub_zero,log_one,zero_pow (by decide : 2≠0),zero_div,zero_add] at h
  linarith

private theorem log_left {t : ℝ} (ht : 0 ≤ t) :
    t-log (1+t) ≤ t^2/2 := by
  let f := fun x : ℝ => x^2/2-x+log (1+x)
  have hd (x : ℝ) (hx : -1<x) : HasDerivAt f (x^2/(1+x)) x := by
    have hne : 1+x≠0 := by linarith
    have h := (hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)
    convert ((((hasDerivAt_id x).pow 2).div_const 2).sub (hasDerivAt_id x)).add
      (h.log hne) using 1
    · funext y
      rfl
    · dsimp
      field_simp [hne]
      ring
  have hm : MonotoneOn f (Ioi (-1)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      intro x hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      rw [(hd x hx).deriv]
      exact div_nonneg (sq_nonneg _) (by change -1<x at hx; linarith)
  have h := hm (show (0:ℝ)∈Ioi (-1) by norm_num) (show t∈Ioi (-1) by change -1<t; linarith) ht
  simp only [f,add_zero,log_one,zero_pow (by decide : 2≠0),zero_div,sub_zero] at h
  linarith

variable {ι : Type*} [Fintype ι]

def mean (a m : ι → ℝ) := ∑ i, a i*(1+(m i)^2)

def varianceTerm (a m : ι → ℝ) := ∑ i, (a i)^2*(1+2*(m i)^2)

theorem mgf_upper (a m : ι → ℝ) {h C : ℝ} (ha : ∀ i, 0 ≤ a i) (hC : ∀ i, a i ≤ C)
    (hh : 0 ≤ h) (hd : 0 < 1-2*h*C) :
    Spectral.logMoment a m h - h*mean a m ≤ h^2*varianceTerm a m/(1-2*h*C) := by
  unfold Spectral.logMoment mean varianceTerm
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  let t := 2*h*a i
  have t0 : 0 ≤ t := mul_nonneg (by positivity) (ha i)
  have ht : t ≤ 2*h*C := by dsimp [t]; gcongr; exact hC i
  have h1 : t<1 := by linarith
  have hh1 : 0<1-t := sub_pos.mpr h1
  have hlog := log_right t0 h1
  have hlocal :
      -log (1-t)/2+(1/(1-t)-1)*(m i)^2/2-h*(a i*(1+(m i)^2)) ≤
      h^2*((a i)^2*(1+2*(m i)^2))/(1-t) := by
    have hfrac : (1/(1-t)-1) - t = t^2/(1-t) := by field_simp; ring

    calc
      _ = (-log (1-t)-t)/2 + ((1/(1-t)-1)-t)*(m i)^2/2 := by dsimp [t]; ring
      _ ≤ (t^2/(2*(1-t)))/2+(t^2/(1-t))*(m i)^2/2 := by rw [hfrac]; gcongr
      _ = _ := by field_simp [hh1.ne']; dsimp [t]; ring
  apply hlocal.trans
  exact div_le_div_of_nonneg_left (by positivity) hd (by linarith)

theorem mgf_lower (a m : ι → ℝ) {h : ℝ} (ha : ∀ i, 0 ≤ a i) (hh : 0 ≤ h) :
    Spectral.logMoment a m (-h) + h*mean a m ≤ h^2*varianceTerm a m := by
  unfold Spectral.logMoment mean varianceTerm
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let t := 2*h*a i
  have ht : 0 ≤ t := mul_nonneg (by positivity) (ha i)
  have hden : 0 < 1+t := by linarith
  have hfrac : (1/(1+t)-1)+t=t^2/(1+t) := by field_simp; ring
  have hsmall : t^2/(1+t) ≤ t^2 := (div_le_self (sq_nonneg _) (by linarith))
  rw [show 1-2*(-h)*a i=1+t by dsimp [t]; ring]
  calc
    _ = (t-log (1+t))/2 + ((1/(1+t)-1)+t)*(m i)^2/2 := by dsimp [t]; ring
    _ ≤ t^2/2/2+t^2*(m i)^2/2 := by rw [hfrac]; gcongr; exact log_left ht
    _ = _ := by dsimp [t]; ring

private theorem markov (a m : ι → ℝ) (h r : ℝ) (hh : ∀ i, 0<1-2*h*a i) :
    (GaussianNorm.law m).real {y | h*r≤h*Spectral.squared a y} ≤ exp (Spectral.logMoment a m h-h*r) := by
  have hm := Spectral.moment a m hh
  have hi : Integrable (fun x => exp (h*Spectral.squared a x)) (GaussianNorm.law m) := by
    by_contra hn
    rw [integral_undef hn] at hm
    exact (exp_pos _).ne hm
  have hm' := mul_meas_ge_le_integral_of_nonneg (μ := GaussianNorm.law m)
    (ae_of_all _ fun _ => (exp_pos _).le) hi (exp (h*r))
  rw [hm] at hm'
  rw [exp_sub]
  apply (le_div_iff₀ (exp_pos _)).mpr
  rw [mul_comm]
  simpa only [exp_le_exp] using hm'

private theorem variance_pos (a m : ι → ℝ) (ha : ¬ ∀ i, a i=0) :
    0 < varianceTerm a m := by
  obtain ⟨i,hi⟩ := not_forall.mp ha
  apply Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (by positivity))
  exact ⟨i,Finset.mem_univ _,mul_pos (sq_pos_of_ne_zero hi) (by positivity)⟩

theorem upper_tail (a m : ι → ℝ) {C x : ℝ} (ha : ∀ i, 0≤a i) (hC : ∀ i, a i≤C)
    (hC0 : 0≤C) (hx : 0<x) :
    (GaussianNorm.law m).real {y | mean a m+2*√(varianceTerm a m*x)+2*C*x<Spectral.squared a y}
      ≤ exp (-x) := by
  by_cases h0 : ∀ i, a i=0
  · have he : {y | mean a m+2*√(varianceTerm a m*x)+2*C*x<Spectral.squared a y}=∅ := by
      ext y
      simp [mean,varianceTerm,Spectral.squared,h0,not_lt.mpr (show 0≤2*C*x by positivity)]
    rw [he,measureReal_empty]
    positivity
  let V := varianceTerm a m
  have hV : 0<V := variance_pos a m h0
  have hA := sqrt_pos.mpr hV
  have hB := sqrt_pos.mpr hx
  let D := √V+2*C*√x
  have hD : 0<D := by dsimp [D]; positivity
  let h := √x/D
  have hh : 0<h := div_pos hB hD
  have hden : 1-2*h*C=√V/D := by dsimp [h,D]; field_simp; ring
  have hdom : 0<1-2*h*C := hden.symm ▸ div_pos hA hD
  have hd i : 0<1-2*h*a i := by
    have := mul_le_mul_of_nonneg_left (hC i) (show 0≤2*h by positivity)
    linarith
  let r := mean a m+2*√(V*x)+2*C*x
  have he : h^2*V/(1-2*h*C)-h*(2*√(V*x)+2*C*x) = -x := by
    rw [hden,sqrt_mul hV.le]
    dsimp [h]
    field_simp [hA.ne',hD.ne']
    dsimp [D]
    nlinarith only [sq_sqrt hV.le,sq_sqrt hx.le]
  apply (measureReal_mono (show {y | r<Spectral.squared a y} ⊆ {y | h*r≤h*Spectral.squared a y}
    from fun _ hy => mul_le_mul_of_nonneg_left hy.le hh.le)).trans
  apply (markov a m h r hd).trans
  apply exp_le_exp.mpr
  have hmg := mgf_upper a m ha hC hh.le hdom
  dsimp only [r,V] at he ⊢
  linarith

theorem lower_tail (a m : ι → ℝ) {x : ℝ} (ha : ∀ i, 0≤a i) (hx : 0<x) :
    (GaussianNorm.law m).real {y | Spectral.squared a y < mean a m-2*√(varianceTerm a m*x)}
      ≤ exp (-x) := by
  by_cases h0 : ∀ i, a i=0
  · simp [mean,varianceTerm,Spectral.squared,h0,(exp_pos (-x)).le]
  let V := varianceTerm a m
  have hV : 0<V := variance_pos a m h0
  let h := √x/√V
  have hh : 0<h := div_pos (sqrt_pos.mpr hx) (sqrt_pos.mpr hV)
  have hd i : 0<1-2*(-h)*a i := by nlinarith [mul_nonneg hh.le (ha i)]
  let r := mean a m - 2*√(V*x)
  have he : h^2*V-h*(2*√(V*x)) = -x := by
    rw [sqrt_mul hV.le]
    dsimp [h]
    field_simp [(sqrt_pos.mpr hV).ne']
    nlinarith [sq_sqrt hV.le,sq_sqrt hx.le]
  apply (measureReal_mono (show {y | Spectral.squared a y<r} ⊆ {y | -h*r ≤ -h*Spectral.squared a y}
    from fun _ hy => mul_le_mul_of_nonpos_left hy.le (neg_nonpos.mpr hh.le))).trans
  apply (markov a m (-h) r hd).trans
  apply exp_le_exp.mpr
  have hmg := mgf_lower a m ha hh.le
  dsimp only [r,V] at he ⊢
  linarith

end
end ConfidenceBalls.TraceTails
