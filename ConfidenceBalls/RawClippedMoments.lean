module

public import ConfidenceBalls.RawClipping

/-! Explicit bounds on the vector displacement and the entire directional
covariance of the clipped row, for a pilot-centered Euclidean truncation. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

noncomputable section

def clippedMean {d : ℕ} (P : Measure (V d)) (a : V d) (T : ℝ) :=
  ∫ x,clipped a T x ∂P

def centeredClipped {d : ℕ} (P : Measure (V d)) (a : V d) (T : ℝ) :=
  P.map (fun x => clipped a T x-clippedMean P a T)

instance {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] (a : V d) (T : ℝ) :
    IsProbabilityMeasure (centeredClipped P a T) :=
  (Measure.isProbabilityMeasure_map_iff ((measurable_clipped a T).sub_const _).aemeasurable).mpr inferInstance

private theorem mean_projection {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {a : V d} (ha : ‖a‖≤1) {T : ℝ} (hT : 0≤T) (u : V d) :
    (∫ x,⟪clipped a T x,u⟫ ∂P)=⟪clippedMean P a T,u⟫ := by
  calc
    _ = ∫ x,⟪u,clipped a T x⟫ ∂P := integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
    _ = ⟪u,clippedMean P a T⟫ := integral_inner (clipped_integrable P ha hT) u
    _ = _ := real_inner_comm _ _

theorem clipped_bias {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {q K η : ℝ} (hd : 0<d) (hq : 2≤q) (hK : 0≤K) (hP : PolynomialRow P q K) (hc : IsotropicRow P η)
    {a : V d} (ha : ‖a‖≤1) {T : ℝ} (hT : 1≤T) :
    ‖clippedMean P a T‖≤3*K*T^(1-q) := by
  let m := clippedMean P a T
  by_cases hm : m=0
  · change ‖m‖≤_
    rw [hm,norm_zero]
    exact mul_nonneg (by positivity) (rpow_nonneg (zero_le_one.trans hT) _)
  · let u := ‖m‖⁻¹ • m
    have hu : ‖u‖=1 := norm_smul_inv_norm hm
    have H := clipped_projection_difference P hd hq hP hc ha hT u hu
    rw [mean_projection P ha (zero_le_one.trans hT)] at H
    change |⟪m,‖m‖⁻¹ • m⟫|≤_ at H
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm),
      one_mul,abs_of_nonneg (norm_nonneg _)] at H
    exact H

theorem centeredClipped_bound {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {a : V d} (ha : ‖a‖≤1) {T : ℝ} (hT : 0≤T) :
    ∀ᵐ x ∂centeredClipped P a T, ‖x‖≤2*(2+T*√(d:ℝ)) := by
  have H := clipped_bound ha hT
  have hm : ‖clippedMean P a T‖≤2+T*√(d:ℝ) := by
    apply (norm_integral_le_integral_norm (μ := P) (clipped a T)).trans
    have hh := integral_mono (clipped_integrable P ha hT).norm (integrable_const _) H
    simpa only [integral_const,probReal_univ,one_smul] using hh
  apply (ae_map_iff ((measurable_clipped a T).sub_const _).aemeasurable (measurableSet_le (by fun_prop) measurable_const)).2
  exact ae_of_all _ fun x => (norm_sub_le _ _).trans (by linarith only [H x,hm])

private theorem clipped_second {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {q K : ℝ} (hd : 0<d) (hq : 2≤q) (hK : 0≤K) (hP : PolynomialRow P q K)
    {a : V d} (ha : ‖a‖≤1) {T : ℝ} (hT : 1≤T) (u : V d) (hu : ‖u‖=1) :
    let m₂ := ∫ x,⟪clipped a T x,u⟫^2 ∂P
    moment2 P u-2*K*T^(2-q)≤m₂ ∧ m₂≤moment2 P u+K*T^(2-q) := by
  let A := rejected a T
  have hA := measurable_rejected a T
  let Y (x : V d) := ⟪x,u⟫
  obtain ⟨hI,_⟩ := hP.directions u hu
  have hJ : Integrable (fun x => Y x^2) P := by
    apply ((integrable_const 1).add hI).mono' (by dsimp [Y];fun_prop)
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change ⟪x,u⟫^2≤1+|⟪x,u⟫|^q
    rw [← sq_abs]
    rcases le_total |⟪x,u⟫| 1 with h|h
    · nlinarith only [pow_le_pow_left₀ (abs_nonneg _) h 2,rpow_nonneg (abs_nonneg ⟪x,u⟫) q]
    · have h' := rpow_le_rpow_of_exponent_le h hq
      rw [rpow_two] at h'
      linarith
  have hid (x : V d) : ⟪clipped a T x,u⟫^2=Y x^2+A.indicator (fun y => ⟪a,u⟫^2-Y y^2) x := by
    by_cases hx : x∈A
    · rw [clipped,ite_eq_left hx,indicator_of_mem hx];ring
    · rw [clipped,ite_eq_right hx,indicator_of_notMem hx,add_zero]
  have hsub : Integrable (fun x => ⟪a,u⟫^2-Y x^2) P := (integrable_const _).sub hJ
  have hi : Integrable (A.indicator (fun x => ⟪a,u⟫^2-Y x^2)) P := hsub.indicator hA
  have hId : (∫ x,⟪clipped a T x,u⟫^2 ∂P)=moment2 P u+P.real A*⟪a,u⟫^2-(∫ x in A,Y x^2 ∂P) := by
    simp_rw [hid]
    rw [integral_add hJ hi,integral_indicator hA,integral_sub (integrable_const _) hJ.integrableOn,setIntegral_const,smul_eq_mul]
    change (∫ x,Y x^2 ∂P)+_=(∫ x,Y x^2 ∂P)+_-_
    ring
  have hT' := zero_lt_one.trans_le hT
  have hm := rejected_moment P hd hq hP ha hT' u hu (j := 2) (by norm_num) hq
  simp only [rpow_two,sq_abs] at hm
  have hh : (∫ x in A,Y x^2 ∂P)≤2*K*T^(2-q) := hm
  have htail := rejected_mass P hd hq hP ha hT'
  have ht : K/T^q≤K*T^(2-q) := by
    rw [rpow_sub hT',rpow_two]
    have h1 : (1:ℝ)≤T^2 := by simpa using pow_le_pow_left₀ zero_le_one hT 2
    have hh' := mul_le_mul_of_nonneg_left h1 (div_nonneg hK (rpow_nonneg hT'.le q))
    convert hh' using 1 <;> ring
  have hb : ⟪a,u⟫^2≤1 := by
    have hab := (abs_real_inner_le_norm a u).trans (by rwa [hu,mul_one] : ‖a‖*‖u‖≤1)
    simpa using pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hμ : 0≤P.real A := ENNReal.toReal_nonneg
  have hi₀ : (0:ℝ)≤∫ x in A,Y x^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  change _≤(∫ x,⟪clipped a T x,u⟫^2 ∂P) ∧ _≤_
  rw [hId]
  constructor
  · linarith only [hh,mul_nonneg hμ (sq_nonneg ⟪a,u⟫)]
  · have H : P.real A≤K*T^(2-q) := htail.trans ht
    nlinarith only [H,hi₀,mul_le_mul_of_nonneg_left hb hμ]

theorem moment2_smul {d : ℕ} (P : Measure (V d)) (s : ℝ) (u : V d) :
    moment2 P (s • u)=s^2*moment2 P u := by
  simp only [moment2,real_inner_smul_right,mul_pow,integral_const_mul]

/-- Every directional covariance of the centered, actually clipped row
obeys the same deterministic bound; the pilot may be displaced from the
unknown mean by any vector of norm at most one. -/
theorem clipped_isotropic {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {q K η : ℝ} (hd : 0<d) (hq : 2≤q) (hK : 0≤K) (hP : PolynomialRow P q K) (hc : IsotropicRow P η)
    {a : V d} (ha : ‖a‖≤1) {T : ℝ} (hT : 1≤T) :
    IsotropicRow (centeredClipped P a T) (η+(2*K+9*K^2)*T^(2-q)) := by
  let Q := centeredClipped P a T
  let m := clippedMean P a T
  let b := η+(2*K+9*K^2)*T^(2-q)
  have hT₀ := zero_le_one.trans hT
  have hI := clipped_integrable P ha hT₀
  have hcm := measurable_clipped a T
  have Hm (u : V d) : Measurable (fun x => ⟪clipped a T x,u⟫) := by fun_prop
  have hY (u : V d) : MemLp (fun x => ⟪clipped a T x,u⟫) 2 P := by
    apply MemLp.of_bound (Hm u).aestronglyMeasurable ((2+T*√(d:ℝ))*‖u‖)
    exact ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le ((abs_real_inner_le_norm (clipped a T x) u).trans
      (mul_le_mul_of_nonneg_right (clipped_bound ha hT₀ x) (norm_nonneg _)))
  have hmap := ((measurable_clipped a T).sub_const m).aemeasurable (μ := P)
  have huBound (u : V d) (hu : ‖u‖=1) : 1-b≤moment2 Q u ∧ moment2 Q u≤1+b := by
    have H := hY u
    have Hvar := variance_eq_integral (μ := P) (Hm u).aemeasurable
    rw [variance_eq_sub H] at Hvar
    have hmean := mean_projection P ha hT₀ u
    have heq : moment2 Q u=(∫ x,⟪clipped a T x,u⟫^2 ∂P)-(∫ x,⟪clipped a T x,u⟫ ∂P)^2 := by
      rw [moment2,show Q=P.map (fun x => clipped a T x-m) from rfl,integral_map hmap (by fun_prop)]
      simp_rw [inner_sub_left]
      rw [← hmean]
      exact Hvar.symm
    obtain ⟨hl,hh⟩ := clipped_second P hd hq hK hP ha hT u hu
    have hmu := clipped_projection_difference P hd hq hP hc ha hT u hu
    have hab := pow_le_pow_left₀ (abs_nonneg _) hmu 2
    rw [sq_abs,mul_pow] at hab
    have ht : (T^(1-q))^2≤T^(2-q) := by
      rw [← rpow_natCast,← rpow_mul hT₀]
      apply rpow_le_rpow_of_exponent_le hT
      norm_num
      linarith
    have hsq : (∫ x,⟪clipped a T x,u⟫ ∂P)^2≤9*K^2*T^(2-q) := by
      nlinarith only [hab,mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num : (0:ℝ)≤9) (sq_nonneg K))]
    have hL := hc.lower u
    have hU := hc.upper u
    rw [hu,one_pow,mul_one] at hL hU
    rw [heq]
    dsimp [b]
    constructor
    · nlinarith only [hl,hL,hsq]
    · nlinarith only [hh,hU,sq_nonneg (∫ x,⟪clipped a T x,u⟫ ∂P),mul_nonneg hK (rpow_nonneg hT₀ (2-q)),
        mul_nonneg (sq_nonneg K) (rpow_nonneg hT₀ (2-q))]
  have hall (u : V d) : (1-b)*‖u‖^2≤moment2 Q u ∧ moment2 Q u≤(1+b)*‖u‖^2 := by
    by_cases hz : u=0
    · simp [hz,moment2]
    · let v := ‖u‖⁻¹ • u
      have hv : ‖v‖=1 := norm_smul_inv_norm hz
      have hrepr : ‖u‖ • v=u := by rw [show v=‖u‖⁻¹ • u from rfl,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]
      have hmoment : moment2 Q u=‖u‖^2*moment2 Q v := by rw [← hrepr,moment2_smul];rw [hrepr]
      obtain ⟨hl,hh⟩ := huBound v hv
      rw [hmoment]
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg ‖u‖)]
      · nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖u‖)]
  refine ⟨?_,fun u => (hall u).1,fun u => (hall u).2⟩
  intro u
  rw [centeredClipped,integral_map hmap (by fun_prop)]
  simp_rw [inner_sub_left]
  rw [integral_sub ((hY u).integrable one_le_two) (integrable_const _),mean_projection P ha hT₀ u,integral_const,probReal_univ,one_smul]
  exact sub_self _

end
end ConfidenceBalls.Raw
