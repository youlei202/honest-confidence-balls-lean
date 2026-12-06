module

public import ConfidenceBalls.RawPolyMoment
public import Mathlib.MeasureTheory.Function.L2Space

/-! Truncation about a preliminary center of a row with directional
polynomial moments. The estimates use the true row measure and allow
arbitrary dependence among its coordinates. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

def rejected {d : ℕ} (a : V d) (T : ℝ) : Set (V d) :=
  {x | 1+T*√(d:ℝ)<‖x-a‖}

theorem measurable_rejected {d : ℕ} (a : V d) (T : ℝ) : MeasurableSet (rejected a T) :=
  measurableSet_lt measurable_const (by fun_prop)

def clipped {d : ℕ} (a : V d) (T : ℝ) (x : V d) : V d := by
  classical
  exact if x∈rejected a T then a else x

theorem measurable_clipped {d : ℕ} (a : V d) (T : ℝ) : Measurable (clipped a T) :=
  Measurable.ite (measurable_rejected a T) measurable_const measurable_id

theorem clipped_bound {d : ℕ} {a : V d} (ha : ‖a‖≤1) {T : ℝ} (hT : 0≤T) (x : V d) :
    ‖clipped a T x‖≤2+T*√(d:ℝ) := by
  by_cases hx : x∈rejected a T
  · rw [clipped,ite_eq_left hx]
    linarith [mul_nonneg hT (sqrt_nonneg (d:ℝ))]
  · rw [clipped,ite_eq_right hx]
    have H : ‖x-a‖≤1+T*√(d:ℝ) := le_of_not_gt hx
    have hh := norm_add_le (x-a) a
    rw [sub_add_cancel] at hh
    linarith

theorem clipped_integrable {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {a : V d} (ha : ‖a‖≤1) {T : ℝ} (hT : 0≤T) :
    Integrable (clipped a T) P := by
  apply Integrable.mono' (integrable_const (2+T*√(d:ℝ))) (measurable_clipped a T).aestronglyMeasurable
  exact ae_of_all _ (clipped_bound ha hT)

theorem rejected_mass {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {q K : ℝ} (hd : 0<d) (hq : 2≤q) (hP : PolynomialRow P q K)
    {a : V d} (ha : ‖a‖≤1) {T : ℝ} (hT : 0<T) :
    P.real (rejected a T)≤K/T^q := by
  let A := rejected a T
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hp := sqrt_pos.2 hd'
  have hg (x : V d) (hx : x∈A) : (T*√(d:ℝ))^q≤‖x‖^q := by
    change 1+T*√(d:ℝ)<‖x-a‖ at hx
    exact rpow_le_rpow (mul_nonneg hT.le hp.le) (by linarith [norm_sub_le x a]) (by linarith)
  obtain ⟨hi,hM⟩ := poly_norm_moment P hd hq hP
  have hh := (setIntegral_mono_on (integrableOn_const (measure_ne_top P A)) hi.integrableOn (measurable_rejected a T) hg).trans
    ((setIntegral_le_integral hi (ae_of_all _ fun x => rpow_nonneg (norm_nonneg x) q)).trans hM)
  rw [setIntegral_const,smul_eq_mul,mul_rpow hT.le hp.le] at hh
  apply (le_div_iff₀ (rpow_pos_of_pos hT q)).2
  apply (le_of_mul_le_mul_right _ (rpow_pos_of_pos hp q))
  simpa only [mul_assoc] using hh

/-- On rejected rows the j-th directional moment loses q-j powers of
the clipping threshold, without any dependence assumption. -/
theorem rejected_moment {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {q K : ℝ} (hd : 0<d) (hq : 2≤q) (hP : PolynomialRow P q K)
    {a : V d} (ha : ‖a‖≤1) {T : ℝ} (hT : 0<T) (u : V d) (hu : ‖u‖=1)
    {j : ℝ} (hj : 0≤j) (hjq : j≤q) :
    (∫ x in rejected a T, |⟪x,u⟫|^j ∂P)≤2*K*T^(j-q) := by
  obtain ⟨hi,hM⟩ := hP.directions u hu
  have hh := event_moment P (by fun_prop) hT hj hjq hi hM (measurable_rejected a T)
  apply hh.trans
  have hg := mul_le_mul_of_nonneg_left (rejected_mass P hd hq hP ha hT) (rpow_nonneg hT.le j)
  have he : T^j*(K/T^q)=K*T^(j-q) := by rw [Real.rpow_sub hT];ring
  nlinarith only [hg,he]

/-- Comparison of direction projections before and after the rejection. -/
theorem clipped_projection_difference {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {q K η : ℝ} (hd : 0<d) (hq : 2≤q) (hP : PolynomialRow P q K) (hc : IsotropicRow P η)
    {a : V d} (ha : ‖a‖≤1) {T : ℝ} (hT : 1≤T) (u : V d) (hu : ‖u‖=1) :
    |∫ x, ⟪clipped a T x,u⟫ ∂P|≤3*K*T^(1-q) := by
  let A := rejected a T
  have hT' := zero_lt_one.trans_le hT
  have hAu : |⟪a,u⟫|≤1 := (abs_real_inner_le_norm a u).trans (by rwa [hu,mul_one])
  obtain ⟨hI,hM⟩ := hP.directions u hu
  have hK : 0≤K := (integral_nonneg (fun x => rpow_nonneg (abs_nonneg ⟪x,u⟫) q)).trans hM
  have hJ : Integrable (fun x => ⟪x,u⟫) P := by
    apply ((integrable_const 1).add hI).mono' (by fun_prop)
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs]
    change |⟪x,u⟫|≤1+|⟪x,u⟫|^q
    rcases le_total |⟪x,u⟫| 1 with h|h
    · linarith [rpow_nonneg (abs_nonneg ⟪x,u⟫) q]
    · have h' := rpow_le_rpow_of_exponent_le h (by linarith : 1≤q)
      rw [rpow_one] at h'
      linarith
  have hsplit : (∫ x,⟪clipped a T x,u⟫ ∂P)=∫ x in A, ⟪a,u⟫-⟪x,u⟫ ∂P := by
    have hid (x : V d) : ⟪clipped a T x,u⟫=⟪x,u⟫+A.indicator (fun y => ⟪a,u⟫-⟪y,u⟫) x := by
      by_cases hx : x∈A
      · rw [clipped,ite_eq_left hx,indicator_of_mem hx];ring
      · rw [clipped,ite_eq_right hx,indicator_of_notMem hx,add_zero]
    simp_rw [hid]
    have hI' : Integrable (fun y => ⟪a,u⟫-⟪y,u⟫) P := (integrable_const _).sub hJ
    have hIA : Integrable (A.indicator (fun y => ⟪a,u⟫-⟪y,u⟫)) P := hI'.indicator (measurable_rejected a T)
    rw [integral_add hJ hIA,hc.centered,zero_add,integral_indicator (measurable_rejected a T)]
  rw [hsplit,← Real.norm_eq_abs]
  have hh := norm_integral_le_integral_norm (μ := P.restrict A) (fun x => ⟪a,u⟫-⟪x,u⟫)
  apply hh.trans
  have hh' := integral_mono (μ := P.restrict A) (f := fun x => ‖⟪a,u⟫-⟪x,u⟫‖)
    (g := fun x => 1+‖⟪x,u⟫‖) (((integrable_const _).sub hJ.integrableOn).norm) ((integrable_const 1).add hJ.integrableOn.norm)
    (fun x => by
      change ‖⟪a,u⟫-⟪x,u⟫‖≤1+‖⟪x,u⟫‖
      rw [Real.norm_eq_abs,Real.norm_eq_abs]
      linarith [abs_sub ⟪a,u⟫ ⟪x,u⟫])
  change (∫ x in A, ‖⟪a,u⟫-⟪x,u⟫‖ ∂P)≤(∫ x in A,1+‖⟪x,u⟫‖ ∂P) at hh'
  rw [integral_add (integrable_const _) hJ.integrableOn.norm,setIntegral_const,smul_eq_mul,mul_one] at hh'
  apply hh'.trans
  have hm := rejected_moment P hd hq hP ha hT' u hu (j := 1) zero_le_one (by linarith)
  simp only [rpow_one,← Real.norm_eq_abs] at hm
  have hmass := rejected_mass P hd hq hP ha hT'
  have ht : K/T^q≤K*T^(1-q) := by
    rw [Real.rpow_sub hT',rpow_one]
    exact (by have hh := mul_le_mul_of_nonneg_left hT (div_nonneg hK (rpow_nonneg hT'.le q));convert hh using 1 <;> ring)
  dsimp only [A]
  linarith only [hm,hmass,ht]

end
end ConfidenceBalls.Raw
