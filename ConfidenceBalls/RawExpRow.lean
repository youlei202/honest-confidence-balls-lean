module

public import ConfidenceBalls.RawExpVariance
public import ConfidenceBalls.RawProjection

/-! Transform and characteristic estimates for the original unbounded
vector row, under the paper's unit-direction exponential moment assumption. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

def scaledProjection {d : ℕ} (K : ℝ) (u x : V d) := ⟪x,u⟫/(K*‖u‖)

structure ExponentialRow {d : ℕ} (P : Measure (V d)) (K : ℝ) : Prop where
  positive : 0<K
  directions : ∀ u : V d, ‖u‖=1 → ExpMoment P (fun x => ⟪x,u⟫/K)

theorem ExponentialRow.scaled {d : ℕ} {P : Measure (V d)} [IsProbabilityMeasure P] {K : ℝ}
    (hP : ExponentialRow P K) (u : V d) : ExpMoment P (scaledProjection K u) := by
  by_cases hu : u=0
  · subst u
    rw [show scaledProjection K (0:V d)=(fun _ => 0) by ext; simp [scaledProjection]]
    refine ⟨measurable_const,?_,?_⟩ <;> simp
  · let w := ‖u‖⁻¹ • u
    have hu' := norm_pos_iff.mpr hu
    have hw : ‖w‖=1 := by rw [show w=‖u‖⁻¹ • u from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu'),inv_mul_cancel₀ hu'.ne']
    have h := hP.directions w hw
    convert h using 1
    ext x
    rw [scaledProjection,show w=‖u‖⁻¹ • u from rfl,real_inner_smul_right]
    ring

private theorem scale_proj {d : ℕ} {K : ℝ} (hK : 0<K) (u x : V d) :
    ⟪x,u⟫=(K*‖u‖)*scaledProjection K u x := by
  by_cases hu : u=0
  · simp [hu]
  · rw [scaledProjection,mul_div_cancel₀ _ (mul_ne_zero hK.ne' (norm_ne_zero_iff.mpr hu))]

private theorem centered_proj {d : ℕ} {P : Measure (V d)} {η : ℝ} (hc : IsotropicRow P η)
    (K : ℝ) (u : V d) : ∫ x, scaledProjection K u x ∂P=0 := by
  simp only [scaledProjection,integral_div,hc.centered,zero_div]

private theorem squared_proj {d : ℕ} (P : Measure (V d)) {K : ℝ} (hK : 0<K) (u : V d) :
    (K*‖u‖)^2*(∫ x,scaledProjection K u x^2 ∂P)=moment2 P u := by
  rw [← integral_const_mul,moment2]
  exact integral_congr_ae (ae_of_all _ fun x => by
    change (K*‖u‖)^2*scaledProjection K u x^2=⟪x,u⟫^2
    rw [scale_proj hK u x]
    ring)

theorem exp_row_mgf {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {K η : ℝ} (hP : ExponentialRow P K) (hc : IsotropicRow P η)
    (h : V d) (hs : K*‖h‖≤1/2) :
    Integrable (fun x => exp ⟪x,h⟫) P ∧
      normalizer P h≤exp (moment2 P h/2+192*(K*‖h‖)^3) := by
  let a := K*‖h‖
  let g := scaledProjection K h
  have ha : 0≤a := mul_nonneg hP.positive.le (norm_nonneg _)
  obtain ⟨hi,_,hM⟩ := exp_mgf P (hP.scaled h) (centered_proj hc K h) ha hs
  have hfun : (fun x => ⟪x,h⟫)=fun x => a*g x := funext (scale_proj hP.positive h)
  change Integrable (fun x => exp (a*g x)) P at hi
  change (∫ x,exp (a*g x) ∂P)≤1+a^2*(∫ x,g x^2 ∂P)/2+a^3*expMomentConstant 3 at hM
  have Hsq : a^2*(∫ x,g x^2 ∂P)=moment2 P h := squared_proj P hP.positive h
  have hid : (fun x => exp ⟪x,h⟫)=fun x => exp (a*g x) := funext (fun x => congrArg exp (congrFun hfun x))
  rw [normalizer,hid]
  refine ⟨hi,?_⟩
  apply hM.trans
  rw [Hsq]
  have h' := add_one_le_exp (moment2 P h/2+192*a^3)
  norm_num [expMomentConstant] at *
  linarith

theorem exp_row_char {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {K η : ℝ} (hP : ExponentialRow P K) (hc : IsotropicRow P η)
    (h u : V d) (n : ℕ) (hs : K*‖h‖≤1/2)
    (hsmall : moment2 P u+192*(K*‖h‖)*(K*‖u‖)^2≤2) :
    let a := K*‖h‖
    let b := K*‖u‖
    ‖charFun (tilt P h) u‖^n≤exp ((n:ℝ)*(-moment2 P u/2+(750*a+1200000*b)*b^2)) := by
  let a := K*‖h‖
  let b := K*‖u‖
  let g := scaledProjection K h
  let f := scaledProjection K u
  let Q := tilt P h
  have ha : 0≤a := mul_nonneg hP.positive.le (norm_nonneg _)
  have hb : 0≤b := mul_nonneg hP.positive.le (norm_nonneg _)
  have hfun : (fun x => ⟪x,h⟫)=fun x => a*g x := funext (scale_proj hP.positive h)
  have hQ : Q=P.tilted (fun x => a*g x) := congrArg P.tilted hfun
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_tilted (exp_row_mgf P hP hc h hs).1
  let m := ∫ x,f x ∂Q
  obtain ⟨hmem,hl,hu,h₃⟩ := centered_exp_moments P (hP.scaled u) (hP.scaled h)
    (centered_proj hc K u) (centered_proj hc K h) ha hs
  change MemLp f 3 (P.tilted (fun x => a*g x)) at hmem
  rw [← hQ] at hmem hl hu h₃
  have hfu : (fun x => ⟪x,u⟫)=fun x => b*f x := funext (scale_proj hP.positive u)
  have hm : (∫ x, ⟪x,u⟫ ∂Q)=b*m := by rw [show (∫ x, ⟪x,u⟫ ∂Q)=∫ x,b*f x ∂Q by rw [hfu],integral_const_mul]
  let D x := ⟪x,u⟫-∫ y, ⟪y,u⟫ ∂Q
  have hD (x : V d) : D x=b*(f x-m) := by rw [show D x=⟪x,u⟫-_ from rfl,hm,scale_proj hP.positive u];ring
  have h₂id : (∫ x,D x^2 ∂Q)=b^2*(∫ x,(f x-m)^2 ∂Q) := by simp_rw [hD,mul_pow];rw [integral_const_mul]
  have h₃id : (∫ x,|D x|^3 ∂Q)=b^3*(∫ x,|f x-m|^3 ∂Q) := by
    simp_rw [hD,abs_mul,abs_of_nonneg hb,mul_pow]
    rw [integral_const_mul]
  have hvar : b^2*(∫ x,f x^2 ∂P)=moment2 P u := squared_proj P hP.positive u
  change (∫ x,f x^2 ∂P)-1500*a≤(∫ x,(f x-m)^2 ∂Q) at hl
  change (∫ x,(f x-m)^2 ∂Q)≤(∫ x,f x^2 ∂P)+192*a at hu
  change (∫ x,|f x-m|^3 ∂Q)≤300000 at h₃
  have hsmall' : (∫ x,D x^2 ∂Q)≤2 := by
    change moment2 P u+192*a*b^2≤2 at hsmall
    nlinarith only [hsmall,hvar,h₂id,mul_le_mul_of_nonneg_left hu (sq_nonneg b)]
  have hmem' : MemLp (fun x => ⟪x,u⟫) 3 Q := by rw [hfu];exact hmem.const_mul b
  have hh := projection_characteristic Q u n hmem' hsmall'
  apply hh.trans (exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  change -(∫ x,D x^2 ∂Q)/2+4*(∫ x,|D x|^3 ∂Q)≤-moment2 P u/2+(750*a+1200000*b)*b^2
  nlinarith only [h₂id,h₃id,hvar,mul_le_mul_of_nonneg_left hl (sq_nonneg b),mul_le_mul_of_nonneg_left h₃ (pow_nonneg hb 3)]

end
end ConfidenceBalls.Raw
