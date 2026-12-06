module

public import ConfidenceBalls.RawCalibration

/-! Control of deterministic translation and scaling in the Gaussian
reference. This includes the displacement from clipping and the change
between total and main-sample sizes after sample splitting. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

def affineError (d : ℕ) (D L v m : ℝ) :=
  let A := (2*centralMultiplier D+1)*√L
  (d:ℝ)*|log v|/2 + |1-1/v|/2*A^2 + A*m/v

theorem standard_outer {d : ℕ} {D L : ℝ} (hD : 0≤D) (hL : 0<L) (hd : (d:ℝ)≤D*L) :
    stdGaussian (V d) {x | centralMultiplier D*√L≤‖x‖}≤ENNReal.ofReal (exp (-5*L)) := by
  let G := stdGaussian (V d)
  have ha := zero_lt_one.trans_le (centralMultiplier_ge hD)
  have hh := directional_tail G (mul_pos ha (sqrt_pos.2 hL)) (sqrt_pos.2 hL) (L/2) (by
    intro h hnorm
    have H := standard_laplace h
    have hi : Integrable (fun x => exp ⟪x,h⟫) G := Integrable.of_integral_ne_zero (H.trans_ne (exp_pos _).ne')
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    change normalizer G h≤_
    rw [H]
    apply exp_le_exp.mpr
    have hg := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [sq_sqrt hL.le] at hg
    linarith)
  apply hh.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
  rw [show √L*(centralMultiplier D*√L)=centralMultiplier D*L by rw [mul_left_comm,← sq,sq_sqrt hL.le]]
  dsimp [centralMultiplier]
  nlinarith only [mul_le_mul_of_nonneg_right hd (log_nonneg (by norm_num : (1:ℝ)≤4)),hL.le]

theorem affine_comparison {d : ℕ} {D L : ℝ} (hD : 0≤D) (hL : 0<L) (hd : (d:ℝ)≤D*L)
    (m : V d) {v : ℝ≥0} (hv : 0<v) (hv' : √(v:ℝ)≤2) (hm : ‖m‖≤√L)
    {E : Set (V d)} (hE : MeasurableSet E) :
    GaussianIsotropic.affine m √(v:ℝ) E ≤
      ENNReal.ofReal (exp (affineError d D L v ‖m‖))*stdGaussian (V d) E+
      ENNReal.ofReal (exp (-5*L)) := by
  let G := stdGaussian (V d)
  let a := centralMultiplier D
  let A := (2*a+1)*√L
  let central : Set (V d) := {z | ‖z‖<A}
  have ha : 1≤a := centralMultiplier_ge hD
  have ha0 := zero_lt_one.trans_le ha
  have hc : MeasurableSet central := measurableSet_lt (by fun_prop) measurable_const
  have hv₀ : (0:ℝ)<v := hv
  have hr : 0≤A := mul_nonneg (by linarith) (sqrt_nonneg _)
  have htail : GaussianIsotropic.affine m √(v:ℝ) centralᶜ≤ENNReal.ofReal (exp (-5*L)) := by
    rw [GaussianIsotropic.affine,Measure.map_apply (by fun_prop) hc.compl]
    apply (measure_mono _).trans (standard_outer hD hL hd)
    intro x hx
    change a*√L≤‖x‖
    by_contra! hlow
    have HH : A≤‖m+√(v:ℝ) • x‖ := le_of_not_gt hx
    have htri := norm_add_le m (√(v:ℝ) • x)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at htri
    change ‖x‖<a*√L at hlow
    change (2*a+1)*√L≤_ at HH
    nlinarith only [HH,htri,hm,hlow,mul_le_mul_of_nonneg_right hv' (norm_nonneg x)]
  let f z := ENNReal.ofReal (prefactor v z*bump v z m)
  have hden : G.withDensity f=GaussianIsotropic.affine m √(v:ℝ) := affine_density m hv
  have hpoint z (hz : z∈central) : prefactor v z*bump v z m≤exp (affineError d D L v ‖m‖) := by
    rw [prefactor,bump,← exp_add,norm_sub_sq_real]
    apply exp_le_exp.mpr
    change _≤(d:ℝ)*|log v|/2+|1-1/(v:ℝ)|/2*A^2+A*‖m‖/(v:ℝ)
    have hz' : ‖z‖≤A := le_of_lt hz
    have hl := mul_le_mul_of_nonneg_left (neg_le_abs (log (v:ℝ))) (Nat.cast_nonneg d : (0:ℝ)≤d)
    have hq := mul_le_mul (le_abs_self (1-1/(v:ℝ))) (pow_le_pow_left₀ (norm_nonneg _) hz' 2) (sq_nonneg ‖z‖) (abs_nonneg _)
    have hip := (real_inner_le_norm z m).trans (mul_le_mul_of_nonneg_right hz' (norm_nonneg _))
    have hinner := (div_le_div_iff_of_pos_right hv₀).2 hip
    have hnegative := div_nonneg (sq_nonneg ‖m‖) hv₀.le
    calc
      _= -(d:ℝ)*log v/2+((1-1/(v:ℝ))*‖z‖^2)/2+⟪z,m⟫/(v:ℝ)-‖m‖^2/(v:ℝ)/2 := by ring
      _≤_ := by linarith only [hl,hq,hinner,hnegative]
  rw [← hden] at htail ⊢
  let c := ENNReal.ofReal (exp (affineError d D L v ‖m‖))
  have HH := Transfer.central_density_transfer G (f := f) (g := fun _ => 1) measurable_const hc hE c _
    (ae_of_all _ fun z hz => by rw [mul_one];exact ENNReal.ofReal_le_ofReal (hpoint z hz)) htail
  have hunit : G.withDensity (fun _ => 1)=G := withDensity_one
  rw [hunit] at HH
  exact HH

/-- Apply the same deterministic affine map to the raw statistic and Gaussian
reference. The resulting Gaussian likelihood change has explicit cost. -/
theorem affine_transfer {d : ℕ} (Q : Measure (V d)) {D L err : ℝ} {tail : ℝ≥0∞}
    (hD : 0≤D) (hL : 0<L) (hd : (d:ℝ)≤D*L)
    (hQ : ∀ F, MeasurableSet F → Q F≤ENNReal.ofReal (exp err)*stdGaussian (V d) F+tail)
    (m : V d) {v : ℝ≥0} (hv : 0<v) (hv' : √(v:ℝ)≤2) (hm : ‖m‖≤√L)
    {E : Set (V d)} (hE : MeasurableSet E) :
    Q.map (fun x => m+√(v:ℝ) • x) E≤
      ENNReal.ofReal (exp (err+affineError d D L v ‖m‖))*stdGaussian (V d) E+
        ENNReal.ofReal (exp (err-5*L))+tail := by
  let f (x : V d) := m+√(v:ℝ) • x
  have hf : Measurable f := by dsimp [f];fun_prop
  rw [Measure.map_apply hf hE]
  apply (hQ _ (hE.preimage hf)).trans
  have HH := affine_comparison hD hL hd m hv hv' hm hE
  rw [GaussianIsotropic.affine,Measure.map_apply hf hE] at HH
  apply add_le_add_left
  apply (mul_le_mul_right HH (ENNReal.ofReal (exp err))).trans_eq
  rw [mul_add,exp_add,ENNReal.ofReal_mul (exp_nonneg _)]
  rw [show exp (err-5*L)=exp err*exp (-5*L) by rw [← exp_add];congr 1;ring]
  rw [ENNReal.ofReal_mul (exp_nonneg _)]
  ring

end
end ConfidenceBalls.Raw
