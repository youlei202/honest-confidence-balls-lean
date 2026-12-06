module

public import ConfidenceBalls.RawCalibration
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The cutoff and confidence calibration for an actually bounded row
when its supporting ball grows with dimension and sample size. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

def boundedConstant (D : ℝ) := 200+4*centralMultiplier D

private theorem exp_two_le : exp 2≤9 := by
  rw [show (2:ℝ)=1+1 by norm_num,exp_add]
  have h : exp 1≤3 := Real.exp_one_lt_three.le
  nlinarith only [mul_le_mul h h (exp_nonneg 1) (by norm_num : (0:ℝ)≤3)]

theorem bounded_calibrated {d n : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {η D L R : ℝ} (hP : IsotropicRow P η) (hη : 0≤η) (hR : ∀ᵐ x ∂P,‖x‖≤R)
    (hR₀ : 1≤R) (hD : 0≤D) (hL : 0<L) (hn : 0<n) (hd : (d:ℝ)≤D*L)
    (hr : eighth (R^2*L/n)≤1/8) (hDr : 24*D*eighth (R^2*L/n)≤1)
    (hsmall : boundedConstant D*(η+eighth (R^2*L/n))≤1/2)
    {E : Set (V d)} (hE : MeasurableSet E) :
    let r := eighth (R^2*L/n)
    smoothedLaw (sumLaw P n (1/√(n:ℝ))) (smoothingVariance r) E ≤
    ENNReal.ofReal (exp (errorCoefficient D (boundedConstant D)*L*(η+r)+exp (-L)))*stdGaussian (V d) E+
      ENNReal.ofReal (exp (-5*L)) := by
  let a := centralMultiplier D
  let s := 1/√(n:ℝ)
  let r := eighth (R^2*L/n)
  let v := smoothingVariance r
  let k := a*r^4
  let M := boundedConstant D
  let δ := η+r
  let u := r/R
  let c₀ := exp (-2*k)-16*R*u*exp (2*k)
  let c := c₀*(1-η)
  let e := η+2*k*(1+η)
  have ha : 1≤a := centralMultiplier_ge hD
  have ha' := zero_lt_one.trans_le ha
  have hR' := zero_lt_one.trans_le hR₀
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hr' : 0<r := eighth_pos (div_pos (mul_pos (pow_pos hR' 2) hL) hn')
  have hx : r^8=R^2*L/n := eighth_pow (div_pos (mul_pos (pow_pos hR' 2) hL) hn').le
  have hu : 0≤u := div_nonneg hr'.le hR'.le
  have hRu : R*u=r := mul_div_cancel₀ _ hR'.ne'
  have hu' : u≤r := (div_le_iff₀ hR').2 (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hR₀ hr'.le)
  have hv : 0<v := pow_pos hr' 4
  have hs : 0<s := by dsimp [s];positivity
  have hNorm : (n:ℝ)*s^2=1 := by dsimp [s];rw [div_pow,sq_sqrt hn'.le];field_simp
  have hsL : R*s*√L=r^4 := by
    apply (sq_eq_sq₀ (mul_nonneg (mul_nonneg hR'.le hs.le) (sqrt_nonneg _)) (pow_nonneg hr'.le 4)).1
    rw [mul_pow,mul_pow,sq_sqrt hL.le,show (r^4)^2=r^8 by ring,hx]
    dsimp [s]
    rw [div_pow,sq_sqrt hn'.le]
    ring
  have hk : R*s*(a*√L)≤k := by rw [mul_left_comm,hsL]
  have hcut : s^2*(L/r^2)≤(v:ℝ)*u^2 := by
    change s^2*(L/r^2)≤r^4*(r/R)^2
    have H := congrArg (fun x : ℝ => x^2) hsL
    simp only [mul_pow,sq_sqrt hL.le] at H
    field_simp [hr'.ne',hR'.ne']
    nlinarith only [H]
  have hr₄ : r^4≤r := (pow_le_pow_of_le_one hr'.le (by linarith only [hr] : r≤1)
    (show 1≤4 by decide)).trans_eq (pow_one r)
  have hk0 : 0≤k := mul_nonneg ha'.le (pow_nonneg hr'.le _)
  have hkr : k≤a*r := mul_le_mul_of_nonneg_left hr₄ ha'.le
  have hM : 1≤M := by change 1≤200+4*a;linarith
  have hδ : 0≤δ := add_nonneg hη hr'.le
  have Hbig : η+4*k+144*r≤M*δ := by
    change _≤(200+4*a)*(η+r)
    nlinarith only [hkr,mul_nonneg ha'.le hη,hη,hr'.le]
  change M*δ≤1/2 at hsmall
  have hk' : k≤1 := by linarith only [Hbig,hsmall,hη,hr'.le]
  have hη' : η≤1 := by linarith only [Hbig,hsmall,hk0,hr'.le]
  have hExp : exp (2*k)≤9 := (exp_le_exp.mpr (by linarith only [hk'])).trans exp_two_le
  have hPos : 1-2*k-144*r≤c₀ := by
    dsimp [c₀]
    rw [show 16*R*u=16*(R*u) by ring,hRu]
    nlinarith only [add_one_le_exp (-2*k),mul_le_mul_of_nonneg_left hExp hr'.le]
  have hpos : 0≤c₀ := by linarith only [Hbig,hsmall,hPos,hη,hk0]
  have Hsmall : exp (2*k)*(1+η)*u^2≤2 := by
    have h1 := mul_le_mul hExp (by linarith only [hη'] : 1+η≤2) (by linarith : 0≤1+η) (by norm_num : (0:ℝ)≤9)
    have h2 := pow_le_pow_left₀ hu (hu'.trans hr) 2
    nlinarith only [mul_le_mul h1 h2 (sq_nonneg u) (by norm_num : (0:ℝ)≤9*2)]
  have he : e≤M*δ := by
    dsimp [e]
    nlinarith only [Hbig,mul_le_mul_of_nonneg_left hη' hk0,hr'.le]
  have hc : 1-M*δ≤(v:ℝ)+c := by
    have h₀ : c₀≤1 := by
      change exp (-2*k)-16*R*u*exp (2*k)≤1
      linarith only [exp_le_one_iff.2 (by linarith only [hk0] : -2*k≤0),
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤16) hR'.le) hu) (exp_nonneg (2*k))]
    dsimp [c]
    nlinarith only [Hbig,hPos,mul_le_mul_of_nonneg_right h₀ hη,hk0,(show (0:ℝ)≤v from hv.le)]
  have HH := bounded_comparison P hP hR hη hη' hs hNorm hv hu hcut hk (mul_pos ha' (sqrt_pos.2 hL))
    (sqrt_pos.2 hL) (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (sqrt_nonneg L)) hk' Hsmall hpos hE
  have hfactor (A : ℝ) : boundedFactor d η R v u (L/r^2) k A=rowFactor d e c v (L/r^2) A := by
    unfold boundedFactor rowFactor
    dsimp only [c,c₀,e]
    ring_nf
  have hbudget := calibrated_budget (stdGaussian (V d) E) hD hL hd hr' hr hDr (v := (v:ℝ)) (H := L/r^2)
    le_rfl (by field_simp;exact le_rfl) hδ hM hsmall he hc (hr₄.trans (le_add_of_nonneg_left hη))
  change smoothedLaw (sumLaw P n s) v E≤_
  apply HH.trans
  rw [hfactor]
  apply le_trans _ hbudget
  apply add_le_add_right
  apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
  dsimp only [e]
  ring_nf
  exact le_rfl

end
end ConfidenceBalls.Raw
