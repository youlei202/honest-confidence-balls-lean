module

public import ConfidenceBalls.RawFactor
public import ConfidenceBalls.RawExpComparison

/-! Calibration of the explicit all-event comparison at the confidence
scale, without a dimension-dependent law in the numerical error. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

def centralMultiplier (D : ℝ) := 16+2*D*log 4
def errorCoefficient (D M : ℝ) := (M+1)/2*(centralMultiplier D)^2+D*M

theorem centralMultiplier_ge {D : ℝ} (hD : 0≤D) : 1≤centralMultiplier D := by
  dsimp [centralMultiplier]
  nlinarith only [mul_nonneg hD (log_nonneg (by norm_num : (1:ℝ)≤4))]

theorem calibrated_budget {d : ℕ} {D L r v H e c δ M : ℝ} (G : ℝ≥0∞)
    (hD : 0≤D) (hL : 0<L) (hd : (d:ℝ)≤D*L) (hr : 0<r) (hr' : r≤1/8)
    (hDr : 24*D*r≤1) (hv : r^4≤v) (hH : L≤r^2*H) (hδ : 0≤δ) (hM : 1≤M)
    (hsmall : M*δ≤1/2) (he : e≤M*δ) (hc : 1-M*δ≤v+c) (hv' : v≤δ) :
    let A := centralMultiplier D*√L
    ENNReal.ofReal (rowFactor d e c v H A)*G+
      ENNReal.ofReal (exp ((1+e+v)/2*(√L)^2+(d:ℝ)*log 4-√L*A/2)) ≤
    ENNReal.ofReal (exp (errorCoefficient D M*L*δ+exp (-L)))*G+ENNReal.ofReal (exp (-5*L)) := by
  let a := centralMultiplier D
  have ha := centralMultiplier_ge hD
  have hM0 : 0≤M := zero_le_one.trans hM
  have hw : 0≤M*δ := mul_nonneg hM0 hδ
  apply add_le_add
  · apply mul_le_mul_left _ G
    apply ENNReal.ofReal_le_ofReal
    apply (rowFactor_bound hD hL hd hr hr' hDr hv hH hw hsmall hc).trans
    apply exp_le_exp.mpr
    rw [mul_pow,sq_sqrt hL.le]
    change (e+v)/2*(a^2*L)+(d:ℝ)*(M*δ)+_≤_
    have h₁ := mul_le_mul_of_nonneg_right (add_le_add he hv') (mul_nonneg (sq_nonneg a) hL.le)
    have h₂ := mul_le_mul_of_nonneg_right hd hw
    dsimp [errorCoefficient]
    change _≤((M+1)/2*a^2+D*M)*L*δ+exp (-L)
    nlinarith only [h₁,h₂]
  · apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    rw [sq_sqrt hL.le,show √L*(centralMultiplier D*√L)=centralMultiplier D*L by
      rw [mul_left_comm,← sq,sq_sqrt hL.le]]
    have hδ' := (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hM hδ : δ≤M*δ)
    have He : e+v≤1 := by linarith only [he,hv',hδ',hsmall]
    have Hl := log_nonneg (by norm_num : (1:ℝ)≤4)
    dsimp [centralMultiplier]
    nlinarith only [mul_le_mul_of_nonneg_right hd Hl,mul_le_mul_of_nonneg_right He hL.le,hL.le]

def eighth (x : ℝ) := √(√(√x))

theorem eighth_pow {x : ℝ} (hx : 0≤x) : (eighth x)^8=x := by
  rw [show (eighth x)^8=(((eighth x)^2)^2)^2 by ring,eighth,sq_sqrt (sqrt_nonneg _),sq_sqrt (sqrt_nonneg _),sq_sqrt hx]

theorem eighth_nonneg (x : ℝ) : 0≤eighth x := sqrt_nonneg _

theorem eighth_pos {x : ℝ} (hx : 0<x) : 0<eighth x := sqrt_pos.2 (sqrt_pos.2 (sqrt_pos.2 hx))

theorem eighth_scale {L x : ℝ} (hL : 0≤L) (hx : 0≤x) : L*eighth x=eighth (L^8*x) := by
  apply (pow_left_inj₀ (mul_nonneg hL (eighth_nonneg x)) (eighth_nonneg _) (by decide : 8≠0)).1
  rw [mul_pow,eighth_pow hx,eighth_pow (mul_nonneg (pow_nonneg hL _) hx)]

theorem tendsto_eighth {ι : Type*} {l : Filter ι} {x : ι→ℝ} (hx : Tendsto x l (nhds 0)) :
    Tendsto (fun i => eighth (x i)) l (nhds 0) := by
  simpa only [eighth,sqrt_zero] using hx.sqrt.sqrt.sqrt

def smoothingVariance (r : ℝ) : ℝ≥0 := ⟨r^4,by positivity⟩

def expConstant (K D : ℝ) := 1+2400000*K^3*(centralMultiplier D+1)

/-- The calibrated finite-sample bound has a single error of order
L times the covariance error plus L times the eighth root of L/n. -/
theorem exponential_calibrated {d n : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {η K D L : ℝ} (hP : IsotropicRow P η) (hη : 0≤η) (hK : ExponentialRow P K)
    (hD : 0≤D) (hL : 0<L) (hn : 0<n) (hd : (d:ℝ)≤D*L)
    (hr : eighth (L/n)≤1/8) (hDr : 24*D*eighth (L/n)≤1)
    (hsA : K*(centralMultiplier D*(eighth (L/n))^4)≤1/2)
    (hsmall : expConstant K D*(η+eighth (L/n))≤1/2)
    {E : Set (V d)} (hE : MeasurableSet E) :
    let r := eighth (L/n)
    smoothedLaw (sumLaw P n (1/√(n:ℝ))) (smoothingVariance r) E ≤
    ENNReal.ofReal (exp (errorCoefficient D (expConstant K D)*L*(η+r)+exp (-L)))*stdGaussian (V d) E+
      ENNReal.ofReal (exp (-5*L)) := by
  let r := eighth (L/n)
  let a := centralMultiplier D
  let s := 1/√(n:ℝ)
  let v := smoothingVariance r
  let M := expConstant K D
  let δ := η+r
  let e := η+384*K^3*(a*r^4)
  let c := 1-η-1500*K^3*(a*r^4)-2400000*K^3*r
  have ha : 1≤a := centralMultiplier_ge hD
  have ha₀ := zero_lt_one.trans_le ha
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hr0 : 0<r := eighth_pos (div_pos hL hn')
  have hv : 0<v := pow_pos hr0 4
  have hx : r^8=L/n := eighth_pow (div_pos hL hn').le
  have hNorm : (n:ℝ)*s^2=1 := by dsimp [s];rw [div_pow,sq_sqrt hn'.le];field_simp
  have hs : 0<s := by dsimp [s];positivity
  have hsL : s*√L=r^4 := by
    apply (sq_eq_sq₀ (mul_nonneg hs.le (sqrt_nonneg _)) (pow_nonneg hr0.le 4)).1
    rw [mul_pow,sq_sqrt hL.le,show (r^4)^2=r^8 by ring,hx]
    dsimp [s]
    rw [div_pow,sq_sqrt hn'.le]
    ring
  have hsA' : s*(a*√L)=a*r^4 := by rw [mul_left_comm,hsL]
  have hcut : s^2*(L/r^2)≤(v:ℝ)*r^2 := by
    change s^2*(L/r^2)≤r^4*r^2
    have hu := congrArg (fun x : ℝ => x^2) hsL
    simp only [mul_pow,sq_sqrt hL.le] at hu
    field_simp [hr0.ne']
    nlinarith only [hu]
  have hR : r^4≤r := by
    apply (pow_le_pow_of_le_one hr0.le (by linarith only [hr] : r≤1) (show 1≤4 by decide)).trans_eq (pow_one r)
  have he : e≤M*δ := by
    dsimp [e,M,expConstant,δ]
    change _≤(1+2400000*K^3*(a+1))*(η+r)
    nlinarith only [mul_le_mul_of_nonneg_left hR (mul_nonneg (pow_nonneg hK.positive.le 3) ha₀.le),
      mul_nonneg (mul_nonneg (pow_nonneg hK.positive.le 3) ha₀.le) hr0.le,
      mul_nonneg (mul_nonneg (pow_nonneg hK.positive.le 3) ha₀.le) hη,mul_nonneg (pow_nonneg hK.positive.le 3) hr0.le,
      mul_nonneg (pow_nonneg hK.positive.le 3) hη,hr0.le]
  have hc : 1-M*δ≤c := by
    dsimp [c,M,expConstant,δ]
    change 1-(1+2400000*K^3*(a+1))*(η+r)≤_
    nlinarith only [mul_le_mul_of_nonneg_left hR (mul_nonneg (pow_nonneg hK.positive.le 3) ha₀.le),
      mul_nonneg (mul_nonneg (pow_nonneg hK.positive.le 3) ha₀.le) hr0.le,
      mul_nonneg (mul_nonneg (pow_nonneg hK.positive.le 3) ha₀.le) hη,mul_nonneg (pow_nonneg hK.positive.le 3) hη,hr0.le]
  have hM : 1≤M := by dsimp [M,expConstant];change 1≤1+2400000*K^3*(a+1);apply le_add_of_nonneg_right;have h := hK.positive;positivity
  change M*δ≤1/2 at hsmall
  have hc0 : 0≤c := by linarith only [hsmall,hc]
  have hsm : (1+η+192*K^3*(a*r^4))*r^2≤2 := by
    have hkr : 0≤K^3*(a*r^4) := mul_nonneg (pow_nonneg hK.positive.le _) (mul_nonneg ha₀.le (pow_nonneg hr0.le _))
    have hh : 1+η+192*K^3*(a*r^4)≤2 := by dsimp [e] at he;nlinarith only [he,hsmall,hkr]
    nlinarith only [mul_le_mul hh (pow_le_pow_left₀ hr0.le (by linarith only [hr] : r≤1) 2) (sq_nonneg r) (by norm_num : (0:ℝ)≤2)]
  have h0 := exponential_comparison P hP hη hK hs hNorm hv hr0.le hcut
    (mul_pos ha₀ (sqrt_pos.2 hL)) (sqrt_pos.2 hL) (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (sqrt_nonneg L))
    (by rw [hsA'];exact hsA) (by rw [hsA'];exact hsm) (by rw [hsA'];exact hc0) hE
  change smoothedLaw (sumLaw P n s) v E≤_
  apply h0.trans
  have hC := calibrated_budget (stdGaussian (V d) E) hD hL hd hr0 hr hDr (v := (v:ℝ)) (H := L/r^2)
    le_rfl (by field_simp;exact le_rfl) (add_nonneg hη hr0.le) hM hsmall he
    (hc.trans (le_add_of_nonneg_left (pow_nonneg hr0.le 4))) (hR.trans (le_add_of_nonneg_left hη))
  simpa only [hsA'] using hC

end
end ConfidenceBalls.Raw
