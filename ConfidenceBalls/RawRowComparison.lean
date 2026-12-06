module

public import ConfidenceBalls.RawBoundedComparison

/-! Composition of the exact density and tail estimates using only
Laplace and characteristic bounds on the **single original row**. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

def rowFactor (d : ℕ) (e c v H A : ℝ) :=
  exp ((e+v)/2*A^2) *
    (exp (-(d:ℝ)*log (v+c)/2)+exp ((d:ℝ)*log (2/v)/2-H/4))

theorem row_comparison {d n : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {s : ℝ} {v : ℝ≥0} {u H A B e c : ℝ} (hs : 0<s) (hn : (n:ℝ)*s^2=1)
    (hv : 0<v) (hu : 0≤u) (hcut : s^2*H≤(v:ℝ)*u^2)
    (hA : 0<A) (hB : 0<B) (hBA : B≤A) (he : 0≤e) (hc : 0≤c)
    (hmgf : ∀ h : V d, ‖h‖≤s*A → Integrable (fun x => exp ⟪x,h⟫) P ∧
      normalizer P h≤exp ((1+e)/2*‖h‖^2))
    (hchar : ∀ h y : V d, ‖h‖≤s*A → ‖y‖≤u → ‖charFun (tilt P h) y‖^n≤
      exp (-(c/2)*((n:ℝ)*‖y‖^2)))
    {E : Set (V d)} (hE : MeasurableSet E) :
    smoothedLaw (sumLaw P n s) v E ≤
      ENNReal.ofReal (rowFactor d e c v H A)*stdGaussian (V d) E+
      ENNReal.ofReal (exp ((1+e+(v:ℝ))/2*B^2+(d:ℝ)*log 4-B*A/2)) := by
  let Q := sumLaw P n s
  let G := stdGaussian (V d)
  let central : Set (V d) := {z | ‖z‖<A}
  have hv' : (0:ℝ)<v := hv
  have hnz (z : V d) : ‖s • z‖=s*‖z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  have hmg (z : V d) (hz : ‖z‖≤A) := hmgf (s • z) ((hnz z).trans_le (mul_le_mul_of_nonneg_left hz hs.le))
  have hLap (z : V d) (hz : ‖z‖≤A) : (normalizer P (s • z))^n≤exp ((1+e)/2*‖z‖^2) := by
    have hh := pow_le_pow_left₀ (integral_exp_pos (hmg z hz).1).le (hmg z hz).2 n
    rw [← exp_nat_mul,hnz,mul_pow,show (n:ℝ)*((1+e)/2*(s^2*‖z‖^2))=
      ((n:ℝ)*s^2)*((1+e)/2*‖z‖^2) by ring,hn,one_mul] at hh
    exact hh
  have hlog : log v+log (1+c/(v:ℝ))=log ((v:ℝ)+c) := by
    rw [← log_mul hv'.ne' (by positivity : 1+c/(v:ℝ)≠0)]
    congr 1
    field_simp
  have hlow z (hz : z∈central) :
      prefactor v z*(∫ x, bump v z x ∂Q)≤rowFactor d e c v H A := by
    have hz' : ‖z‖≤A := le_of_lt hz
    have hlocal (t : V d) (ht : ‖t‖^2≤H) :
        ‖charFun (tilt P (s • z)) (s • ((1/√(v:ℝ)) • t))‖^n≤exp (-(c/(v:ℝ)/2)*‖t‖^2) := by
      let y := s • ((1/√(v:ℝ)) • t)
      have hnorm : ‖y‖^2=(s^2*‖t‖^2)/(v:ℝ) := by
        simp only [y,hnz,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<1/√(v:ℝ)),mul_pow,div_pow,sq_sqrt hv'.le]
        ring
      have hy : ‖y‖≤u := by
        apply (sq_le_sq₀ (norm_nonneg _) hu).mp
        rw [hnorm,div_le_iff₀ hv',mul_comm (u^2)]
        exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans hcut
      have hh := hchar (s • z) y ((hnz z).trans_le (mul_le_mul_of_nonneg_left hz' hs.le)) hy
      apply hh.trans_eq
      rw [hnorm,mul_div_assoc',← mul_assoc,hn,one_mul]
      congr 1
      ring
    have h := density_at P s z hv' (div_nonneg hc hv'.le) (hmg z hz').1 hlocal
    apply h.trans
    have h₀ := mul_le_mul_of_nonneg_left (hLap z hz') (exp_nonneg (-(d:ℝ)*log v/2-‖z‖^2/2+(v:ℝ)*‖z‖^2/2))
    apply (mul_le_mul_of_nonneg_right h₀ (add_nonneg (exp_nonneg _) (exp_nonneg _))).trans
    rw [← exp_add]
    have heq : -(d:ℝ)*log v/2-‖z‖^2/2+(v:ℝ)*‖z‖^2/2+(1+e)/2*‖z‖^2=(e+v)/2*‖z‖^2+(-(d:ℝ)*log v/2) := by ring
    rw [heq,exp_add,mul_assoc,mul_add,← exp_add,← exp_add]
    apply mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' 2) (by positivity))) _
        (add_nonneg (exp_nonneg _) (exp_nonneg _)) (exp_nonneg _)
    apply add_le_add <;> apply exp_le_exp.mpr
    · rw [← hlog];ring_nf;exact le_rfl
    · rw [log_div (by norm_num) hv'.ne'];ring_nf;exact le_rfl
  have htail := directional_tail (smoothedLaw Q v) hA hB ((1+e+(v:ℝ))/2*B^2) (by
    intro h hh
    have ha := hh.trans hBA
    have hId : normalizer (smoothedLaw Q v) h=(normalizer P (s • h))^n*exp ((v:ℝ)*‖h‖^2/2) := by
      rw [smoothed_laplace _ hv'.le,show Q=sumLaw P n s from rfl,normalizer_sum]
    have hp := mul_pos (pow_pos (integral_exp_pos (hmg h ha).1) n) (exp_pos ((v:ℝ)*‖h‖^2/2))
    have hI : Integrable (fun x => exp ⟪x,h⟫) (smoothedLaw Q v) := Integrable.of_integral_ne_zero (hId.trans_ne hp.ne')
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    change normalizer _ h≤_
    rw [hId]
    apply (mul_le_mul_of_nonneg_right (hLap h ha) (exp_nonneg _)).trans
    rw [← exp_add]
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) (by positivity : 0≤1+e+(v:ℝ))])
  let f z := ENNReal.ofReal (prefactor v z*(∫ x, bump v z x ∂Q))
  have hd : G.withDensity f=smoothedLaw Q v := smoothed_density Q hv
  have hc' : centralᶜ={z : V d | A≤‖z‖} := by ext; simp [central]
  rw [← hc',← hd] at htail
  change smoothedLaw Q v E≤_
  rw [← hd]
  have HH := Transfer.central_density_transfer G (f := f) (g := fun _ => 1) measurable_const
    (measurableSet_lt (by fun_prop) measurable_const : MeasurableSet central) hE
    (ENNReal.ofReal (rowFactor d e c v H A)) _ (ae_of_all _ (fun z hz => by
      rw [mul_one];exact ENNReal.ofReal_le_ofReal (hlow z hz))) htail
  have hunit : G.withDensity (fun _ => 1)=G := withDensity_one
  rw [hunit] at HH
  exact HH

end
end ConfidenceBalls.Raw
