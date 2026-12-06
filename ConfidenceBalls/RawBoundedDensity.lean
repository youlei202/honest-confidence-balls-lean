module

public import ConfidenceBalls.RawBoundedChar
public import ConfidenceBalls.RawOuter

/-! A finite-sample smoothed-density comparison for independent bounded
rows. Its hypotheses describe only the original row law and the numerical
frequency scales. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

/-- Centering and directional covariance requirements on a row law. -/
structure IsotropicRow {d : ℕ} (P : Measure (V d)) (η : ℝ) : Prop where
  centered : ∀ t, ∫ x, ⟪x,t⟫ ∂P=0
  lower : ∀ t, (1-η)*‖t‖^2≤moment2 P t
  upper : ∀ t, moment2 P t≤(1+η)*‖t‖^2

private theorem bounded_projection {d : ℕ} {P : Measure (V d)} {R : ℝ}
    (hR : ∀ᵐ x ∂P, ‖x‖≤R) (t : V d) : ∀ᵐ x ∂P, |⟪x,t⟫|≤R*‖t‖ :=
  hR.mono fun x hx => (abs_real_inner_le_norm x t).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- The area under the low-frequency characteristic modulus has the
correct Gaussian determinant to leading order. -/
theorem bounded_density_at {d n : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {η R : ℝ} (hP : IsotropicRow P η) (hR : ∀ᵐ x ∂P, ‖x‖≤R) (hη : 0≤η) (hη' : η≤1)
    (z : V d) {s v u H k : ℝ} (hs : 0<s) (hn : (n:ℝ)*s^2=1)
    (hv : 0<v) (hu : 0≤u) (hcut : s^2*H≤v*u^2) (hk : R*‖s • z‖≤k)
    (hk' : k≤1) (hsmall : exp (2*k)*(1+η)*u^2≤2)
    (hpos : 0≤exp (-2*k)-16*R*u*exp (2*k)) :
    let a := (exp (-2*k)-16*R*u*exp (2*k))*(1-η)/v
    prefactor v z*(∫ x, bump v z x ∂sumLaw P n s) ≤
      exp (-(d:ℝ)*log v/2+((1/2+k)*(1+η)-1/2+v/2)*‖z‖^2) *
      (exp (-(d:ℝ)*log (1+a)/2)+exp ((d:ℝ)*log 2/2-H/4)) := by
  let c := exp (-2*k)-16*R*u*exp (2*k)
  let a := c*(1-η)/v
  have ha : 0≤a := div_nonneg (mul_nonneg hpos (sub_nonneg.mpr hη')) hv.le
  have hR₀ : 0≤R := by obtain ⟨x,hx⟩ := hR.exists; exact (norm_nonneg _).trans hx
  have hk₀ := (mul_nonneg hR₀ (norm_nonneg _)).trans hk
  have hfb := (bounded_projection hR (s • z)).mono fun _ h => h.trans hk
  have hint := (bounded_weights P (by fun_prop) hfb).1
  have hexp : (normalizer P (s • z))^n≤exp ((1/2+k)*(1+η)*‖z‖^2) := by
    have hh := bounded_mgf P (by fun_prop) hfb hk' (hP.centered _)
    change normalizer P (s • z)≤exp ((1/2+k)*moment2 P (s • z)) at hh
    have hp := pow_le_pow_left₀ (integral_exp_pos hint).le hh n
    rw [← exp_nat_mul] at hp
    apply hp.trans (exp_le_exp.mpr ?_)
    have hvz := hP.upper (s • z)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_pow] at hvz
    have hg := mul_le_mul_of_nonneg_left hvz (show 0≤(n:ℝ)*(1/2+k) by positivity)
    have hId : n*((1/2+k)*((1+η)*(s^2*‖z‖^2)))=(1/2+k)*(1+η)*‖z‖^2 := by
      calc
        _ = ((n:ℝ)*s^2)*((1/2+k)*(1+η)*‖z‖^2) := by ring
        _ = _ := by rw [hn,one_mul]
    nlinarith only [hg,hId]
  have hlocal (t : V d) (ht : ‖t‖^2≤H) :
      ‖charFun (tilt P (s • z)) (s • ((1/√v) • t))‖^n≤exp (-(a/2)*‖t‖^2) := by
    let y := s • ((1/√v) • t)
    have hnorm : ‖y‖^2=(s^2*‖t‖^2)/v := by
      simp only [y,norm_smul,Real.norm_eq_abs,abs_of_pos hs,abs_of_pos (by positivity : 0<1/√v),
        mul_pow,div_pow,sq_sqrt hv.le]
      ring
    have hy : ‖y‖≤u := by
      apply (sq_le_sq₀ (norm_nonneg _) hu).mp
      rw [hnorm,div_le_iff₀ hv,mul_comm (u^2)]
      exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans hcut
    have hsmall' : exp (2*k)*moment2 P y≤2 := by
      apply le_trans _ hsmall
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hP.upper y).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (by linarith))) (exp_nonneg _)
    have hh := bounded_tilt_char P (s • z) y n hfb (bounded_projection hR y) (hP.centered _) hsmall'
    apply hh.trans (exp_le_exp.mpr ?_)
    have hUp : -exp (-2*k)/2+8*(R*‖y‖)*exp (2*k)≤-c/2 := by
      dsimp [c]
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hR₀) (exp_nonneg (2*k))]
    have h₂ : 0≤moment2 P y := integral_nonneg fun _ => sq_nonneg _
    have hprod := (mul_le_mul_of_nonneg_right hUp h₂).trans
      (mul_le_mul_of_nonpos_left (hP.lower y) (show -c/2≤0 by linarith only [hpos]))
    have hid : (n:ℝ)*‖y‖^2 = ‖t‖^2/v := by
      rw [hnorm,mul_div_assoc',← mul_assoc,hn,one_mul]
    have hfin : (n:ℝ)*(-(c/2)*((1-η)*‖y‖^2))=-(a/2)*‖t‖^2 := by
      calc
        _ = (-(c/2)*(1-η))*((n:ℝ)*‖y‖^2) := by ring
        _ = _ := by rw [hid];dsimp [a];ring
    nlinarith only [mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg n : (0:ℝ)≤n),hfin]
  have h := density_at P s z hv ha hint hlocal
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (exp_nonneg _) (exp_nonneg _))
  apply (mul_le_mul_of_nonneg_left hexp (exp_nonneg _)).trans_eq
  rw [← exp_add]
  congr 1
  ring

end
end ConfidenceBalls.Raw
