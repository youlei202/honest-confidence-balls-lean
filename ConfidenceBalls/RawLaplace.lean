module

public import ConfidenceBalls.RawBoundedDensity

/-! Laplace transform and tail probability of the observed Gaussian-smoothed
iid sum. The smoothing and possible dependence inside a row are explicit. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

instance {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] (v : ℝ) :
    IsProbabilityMeasure (smoothedLaw P v) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem standard_laplace {d : ℕ} (h : V d) :
    normalizer (stdGaussian (V d)) h=exp (‖h‖^2/2) := by
  let f := innerSL ℝ h
  have H : (stdGaussian (V d)).map f=gaussianReal 0 (‖h‖₊^2) := by
    rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian]
    congr 1
    ext
    simp [f,innerSL_apply_norm,Real.coe_toNNReal _ (sq_nonneg _)]
  have hI : (∫ y : ℝ, exp y ∂gaussianReal 0 (‖h‖₊^2))=exp (‖h‖^2/2) := by
    have hh := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := ‖h‖₊^2)) 1
    simpa [mgf] using hh
  rw [← H,integral_map (by dsimp [f];fun_prop) (by fun_prop)] at hI
  calc
    _ = ∫ x, exp (f x) ∂stdGaussian (V d) :=
      integral_congr_ae (ae_of_all _ fun x => congrArg exp (real_inner_comm h x))
    _ = _ := hI

theorem smoothed_laplace {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {v : ℝ} (hv : 0≤v) (h : V d) :
    normalizer (smoothedLaw P v) h=normalizer P h*exp (v*‖h‖^2/2) := by
  rw [normalizer,smoothedLaw,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [inner_add_left,real_inner_smul_left,← real_inner_smul_right,exp_add]
  rw [integral_prod_mul (f := fun x : V d => exp ⟪x,h⟫) (g := fun x : V d => exp ⟪x,√v • h⟫)]
  change normalizer P h*normalizer (stdGaussian (V d)) (√v • h)=_
  rw [standard_laplace,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hv]

/-- MGF and exponential norm tail of the actual smoothed normalized sum.
Only the range of the original iid rows and their directional covariance
upper bound enter the bound. -/
theorem bounded_outer {d n : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {η R : ℝ} (hP : IsotropicRow P η) (hη : 0≤η) (hR : ∀ᵐ x ∂P, ‖x‖≤R)
    {s v B A k : ℝ} (hs : 0<s) (hn : (n:ℝ)*s^2=1) (hv : 0≤v)
    (hB : 0<B) (hA : 0<A) (hk : R*s*B≤k) (hk' : k≤1) :
    smoothedLaw (sumLaw P n s) v {x | A≤‖x‖} ≤
      ENNReal.ofReal (exp (((1/2+k)*(1+η)+v/2)*B^2+(d:ℝ)*log 4-B*A/2)) := by
  have hR₀ : 0≤R := by obtain ⟨x,hx⟩ := hR.exists;exact (norm_nonneg _).trans hx
  have hk₀ : 0≤k := (mul_nonneg (mul_nonneg hR₀ hs.le) hB.le).trans hk
  apply directional_tail _ hA hB
  intro h hh
  have H : ∀ᵐ x ∂P, |⟪x,s • h⟫|≤k := by
    filter_upwards [hR] with x hx
    apply (abs_real_inner_le_norm x (s • h)).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_mul hx (mul_le_mul_of_nonneg_left hh hs.le) (mul_nonneg hs.le (norm_nonneg _)) hR₀).trans (by linarith only [hk])
  have hi := (bounded_weights P (by fun_prop) H).1
  have hM : 0<normalizer P (s • h) := integral_exp_pos hi
  have hm := bounded_mgf P (by fun_prop) H hk' (hP.centered _)
  change normalizer P (s • h) ≤ exp ((1/2+k)*moment2 P (s • h)) at hm
  let Q := smoothedLaw (sumLaw P n s) v
  have hq : normalizer Q h=(normalizer P (s • h))^n*exp (v*‖h‖^2/2) := by
    rw [show Q=smoothedLaw (sumLaw P n s) v from rfl,smoothed_laplace _ hv,normalizer_sum]
  have hIq : Integrable (fun x => exp ⟪x,h⟫) Q := Integrable.of_integral_ne_zero
    (hq.trans_ne (mul_pos (pow_pos hM _) (exp_pos _)).ne')
  rw [← ofReal_integral_eq_lintegral_ofReal hIq (ae_of_all _ fun _ => exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change normalizer Q h≤_
  rw [hq]
  have hp := pow_le_pow_left₀ hM.le hm n
  rw [← exp_nat_mul] at hp
  apply (mul_le_mul_of_nonneg_right hp (exp_nonneg _)).trans
  rw [← exp_add]
  apply exp_le_exp.mpr
  have hvar := hP.upper (s • h)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_pow] at hvar
  have hterm : (n:ℝ)*((1/2+k)*moment2 P (s • h))≤(1/2+k)*(1+η)*‖h‖^2 := by
    calc
      _ ≤ (n:ℝ)*(1/2+k)*((1+η)*(s^2*‖h‖^2)) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hvar (by positivity : 0≤(n:ℝ)*(1/2+k))
      _ = ((n:ℝ)*s^2)*((1/2+k)*(1+η)*‖h‖^2) := by ring
      _ = _ := by rw [hn,one_mul]
  nlinarith only [hterm,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2)
    (show 0≤(1/2+k)*(1+η)+v/2 by positivity)]

end
end ConfidenceBalls.Raw
