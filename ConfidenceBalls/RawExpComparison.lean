module

public import ConfidenceBalls.RawRowComparison
public import ConfidenceBalls.RawExpRow

/-! All-event Gaussian domination for genuinely unbounded iid vectors with
the paper's directional exponential moment bound. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

/-- Only the centered near-isotropic row law, its unit-direction exponential
moment bound, and deterministic cutoff inequalities appear as assumptions.
The probability on the left is for the empirical sum with independent
Gaussian smoothing. -/
theorem exponential_comparison {d n : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {η K : ℝ} (hP : IsotropicRow P η) (hη : 0≤η) (hK : ExponentialRow P K)
    {s : ℝ} {v : ℝ≥0} {u H A B : ℝ} (hs : 0<s) (hn : (n:ℝ)*s^2=1)
    (hv : 0<v) (hu : 0≤u) (hcut : s^2*H≤(v:ℝ)*u^2)
    (hA : 0<A) (hB : 0<B) (hBA : B≤A) (hsA : K*(s*A)≤1/2)
    (hsmall : (1+η+192*K^3*(s*A))*u^2≤2)
    (hpos : 0≤1-η-1500*K^3*(s*A)-2400000*K^3*u)
    {E : Set (V d)} (hE : MeasurableSet E) :
    let e := η+384*K^3*(s*A)
    let c := 1-η-1500*K^3*(s*A)-2400000*K^3*u
    smoothedLaw (sumLaw P n s) v E ≤
      ENNReal.ofReal (rowFactor d e c v H A)*stdGaussian (V d) E+
      ENNReal.ofReal (exp ((1+e+(v:ℝ))/2*B^2+(d:ℝ)*log 4-B*A/2)) := by
  let e := η+384*K^3*(s*A)
  let c := 1-η-1500*K^3*(s*A)-2400000*K^3*u
  have hK0 := hK.positive
  have he : 0≤e := by dsimp [e];positivity
  have hmgf (h : V d) (hh : ‖h‖≤s*A) : Integrable (fun x => exp ⟪x,h⟫) P ∧
      normalizer P h≤exp ((1+e)/2*‖h‖^2) := by
    obtain ⟨hi,hM⟩ := exp_row_mgf P hK hP h ((mul_le_mul_of_nonneg_left hh hK0.le).trans hsA)
    refine ⟨hi,hM.trans (exp_le_exp.mpr ?_)⟩
    dsimp [e]
    have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (sq_nonneg ‖h‖)) (pow_nonneg hK0.le 3)
    nlinarith only [h',hP.upper h]
  have hchar (h y : V d) (hh : ‖h‖≤s*A) (hy : ‖y‖≤u) :
      ‖charFun (tilt P h) y‖^n≤exp (-(c/2)*((n:ℝ)*‖y‖^2)) := by
    have Hs : moment2 P y+192*(K*‖h‖)*(K*‖y‖)^2≤2 := by
      have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0≤192*K^3)
      have hy' := pow_le_pow_left₀ (norm_nonneg _) hy 2
      have hg := mul_le_mul hh' hy' (sq_nonneg _) (by positivity : 0≤192*K^3*(s*A))
      nlinarith only [hsmall,hP.upper y,hg,mul_le_mul_of_nonneg_left hy' (by positivity : 0≤1+η)]
    have hh' := exp_row_char P hK hP h y n ((mul_le_mul_of_nonneg_left hh hK0.le).trans hsA) Hs
    apply hh'.trans (exp_le_exp.mpr ?_)
    have hg : -moment2 P y/2+(750*(K*‖h‖)+1200000*(K*‖y‖))*(K*‖y‖)^2≤-(c/2)*‖y‖^2 := by
      dsimp [c]
      have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (sq_nonneg ‖y‖)) (pow_nonneg hK0.le 3)
      have h'' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (sq_nonneg ‖y‖)) (pow_nonneg hK0.le 3)
      nlinarith only [h',h'',hP.lower y]
    nlinarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n : (0:ℝ)≤n)]
  exact row_comparison P hs hn hv hu hcut hA hB hBA he hpos hmgf hchar hE

end
end ConfidenceBalls.Raw
