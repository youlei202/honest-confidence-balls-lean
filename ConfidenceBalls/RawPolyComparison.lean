module

public import ConfidenceBalls.RawClippedMoments
public import ConfidenceBalls.RawBoundedCalibration
public import ConfidenceBalls.RawObserved
public import ConfidenceBalls.RawAffine

/-! All-event probability comparison for the sample built from the true
row law after Euclidean clipping about a preliminary center. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

def clipRange (d : ℕ) (T : ℝ) := 2*(2+T*√(d:ℝ))
def clipCovError (q K η T : ℝ) := η+(2*K+9*K^2)*T^(2-q)
def clipDisplacement (q K T : ℝ) (n : ℕ) := √(n:ℝ)*(3*K*T^(1-q))
def clipRoot (d n : ℕ) (L T : ℝ) := eighth ((clipRange d T)^2*L/n)
def clipError (d n : ℕ) (D q K η L T : ℝ) :=
  errorCoefficient D (boundedConstant D)*L*(clipCovError q K η T+clipRoot d n L T)+exp (-L)

/-- Normalized iid sum after actually clipping each original row, with its
actual mean intact. -/
def clippedStatistic {d : ℕ} (P : Measure (V d)) (a : V d) (T : ℝ) (n : ℕ) (L : ℝ) :=
  smoothedLaw (sumLaw (P.map (clipped a T)) n (1/√(n:ℝ))) (smoothingVariance (clipRoot d n L T))

theorem smoothed_iid_map {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] (n : ℕ)
    (s v : ℝ) (f : V d→V d) (hf : Measurable f) :
    smoothedLaw (sumLaw (P.map f) n s) v=((iidLaw P n).prod (stdGaussian (V d))).map
      (fun z => s • (∑ i,f (z.1 i))+√v • z.2) := by
  let _ : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let g (x : Fin n→V d) (i : Fin n) := f (x i)
  have hg : Measurable g := by dsimp [g];fun_prop
  have H := Measure.map_prod_map (iidLaw P n) (stdGaussian (V d)) (f := g) (g := id) hg measurable_id
  rw [Measure.map_id] at H
  rw [smoothed_iid,iidLaw_map P n f hf,H,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem clip_displacement_identity {d n : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    (a : V d) (T L : ℝ) (hn : 0<n) :
    clippedStatistic P a T n L=
    (smoothedLaw (sumLaw (centeredClipped P a T) n (1/√(n:ℝ))) (smoothingVariance (clipRoot d n L T))).map
      (fun x => √(n:ℝ) • clippedMean P a T+x) := by
  let m := clippedMean P a T
  have hm := measurable_clipped a T
  rw [clippedStatistic,smoothed_iid_map P _ _ _ _ hm,centeredClipped,smoothed_iid_map P _ _ _ _ (hm.sub_const _),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  let s := 1/√(n:ℝ)
  let v : ℝ := smoothingVariance (clipRoot d n L T)
  change s • (∑ i,clipped a T (z.1 i))+√v • z.2=
    √(n:ℝ) • m+(s • (∑ i,(clipped a T (z.1 i)-m))+√v • z.2)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hs : s*(n:ℝ)=√(n:ℝ) := by
    dsimp [s]
    field_simp [ne_of_gt (sqrt_pos.2 hn')]
    exact (sq_sqrt hn'.le).symm
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub,smul_smul,hs]
  abel

theorem polynomial_calibrated {d n : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {η q K D L T : ℝ} (hd₀ : 0<d) (hq : 2≤q) (hK : 0≤K) (hP : IsotropicRow P η)
    (hη : 0≤η) (hPoly : PolynomialRow P q K) {a : V d} (ha : ‖a‖≤1) (hT : 1≤T)
    (hD : 0≤D) (hL : 0<L) (hn : 0<n) (hd : (d:ℝ)≤D*L)
    (hr : clipRoot d n L T≤1/8) (hDr : 24*D*clipRoot d n L T≤1)
    (hsmall : boundedConstant D*(clipCovError q K η T+clipRoot d n L T)≤1/2)
    (hdisp : clipDisplacement q K T n≤√L) {E : Set (V d)} (hE : MeasurableSet E) :
    let err := clipError d n D q K η L T
    clippedStatistic P a T n L E≤
      ENNReal.ofReal (exp (err+(2*centralMultiplier D+1)*√L*clipDisplacement q K T n))*
        stdGaussian (V d) E+ENNReal.ofReal (exp (err-5*L))+ENNReal.ofReal (exp (-5*L)) := by
  let Q := centeredClipped P a T
  let r := clipRoot d n L T
  let Y := smoothedLaw (sumLaw Q n (1/√(n:ℝ))) (smoothingVariance r)
  let m := √(n:ℝ) • clippedMean P a T
  let e := clipError d n D q K η L T
  have hcov := clipped_isotropic P hd₀ hq hK hPoly hP ha hT
  have hbound := centeredClipped_bound P ha (zero_le_one.trans hT)
  have hcov0 : 0≤clipCovError q K η T := by dsimp [clipCovError];positivity
  have hR : 1≤clipRange d T := by
    dsimp [clipRange]
    have hp := mul_nonneg (zero_le_one.trans hT) (sqrt_nonneg (d:ℝ))
    linarith
  have hY (F : Set (V d)) (hF : MeasurableSet F) : Y F≤
      ENNReal.ofReal (exp e)*stdGaussian (V d) F+ENNReal.ofReal (exp (-5*L)) :=
    bounded_calibrated Q hcov hcov0 hbound hR hD hL hn hd hr hDr hsmall hF
  have hm : ‖m‖≤clipDisplacement q K T n := by
    rw [show m=√(n:ℝ) • clippedMean P a T from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (clipped_bias P hd₀ hq hK hPoly hP ha hT) (sqrt_nonneg _)
  have H := affine_transfer Y hD hL hd hY m (v := 1) zero_lt_one (by norm_num) (hm.trans hdisp) hE
  simp only [NNReal.coe_one,sqrt_one,one_smul,affineError,log_one,abs_zero,mul_zero,zero_div,
    sub_self,zero_mul,zero_add,div_one] at H
  rw [clip_displacement_identity P a T L hn]
  apply H.trans
  apply add_le_add_left
  apply add_le_add_left
  apply mul_le_mul_left _ (stdGaussian (V d) E)
  apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
  have ha' := zero_lt_one.trans_le (centralMultiplier_ge hD)
  have h := mul_le_mul_of_nonneg_left hm (mul_nonneg (by linarith : 0≤2*centralMultiplier D+1) (sqrt_nonneg L))
  linarith only [h]

end
end ConfidenceBalls.Raw
