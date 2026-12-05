module

public import ConfidenceBalls.Radial
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Exact quadratic exponential moment under the product Gaussian measure
and a finite-confidence bound at the paper's noncentral upper root. -/

@[expose] public section

namespace ConfidenceBalls.GaussianNorm

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

noncomputable section

/-- Completing the square includes the density normalizing factor. -/
theorem tilted_density (m x : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    gaussianPDFReal m 1 x * exp (Radial.optimalTilt v * x^2) =
      exp (log v / 2 + (v-1)*(m^2)/2) * gaussianPDFReal (v*m) v x := by
  have hp : (0:ℝ) < v := by exact_mod_cast hv
  have hs : exp (log v / 2) = √(v:ℝ) := by
    rw [← log_sqrt hp.le, exp_log (sqrt_pos.mpr hp)]
  have he : -(x-m)^2 / (2*(1:ℝ)) + Radial.optimalTilt v*x^2 =
      (v-1)*m^2/2 + -(x-↑v*m)^2/(2*↑v) := by
    unfold Radial.optimalTilt
    field_simp
    ring
  simp only [gaussianPDFReal, NNReal.coe_one]
  rw [mul_assoc, ← exp_add, he, exp_add (log _ / 2), hs, exp_add]
  rw [mul_one, sqrt_mul (show 0 ≤ 2*π by positivity)]
  field_simp

theorem integral_exp_sq (m : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    ∫ x, exp (Radial.optimalTilt v * x^2) ∂gaussianReal m 1 =
      exp (log v / 2 + (v-1)*m^2/2) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  simp_rw [smul_eq_mul, tilted_density m _ hv]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv.ne', mul_one]

variable {ι : Type*} [Fintype ι]

def law (m : ι → ℝ) : Measure (ι → ℝ) := Measure.pi (fun i => gaussianReal (m i) 1)
instance (m : ι → ℝ) : IsProbabilityMeasure (law m) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => gaussianReal (m i) 1)))
def normSq (x : ι → ℝ) : ℝ := ∑ i, (x i)^2

theorem normSq_nonneg (m : ι → ℝ) : 0 ≤ normSq m := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem quadratic_moment (m : ι → ℝ) {v : ℝ≥0} (hv : 0 < v) :
    ∫ x, exp (Radial.optimalTilt v * normSq x) ∂law m =
      exp ((Fintype.card ι : ℝ)*log v/2 + (v-1)*normSq m/2) := by
  unfold normSq law
  simp_rw [Finset.mul_sum, exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun i x => exp (Radial.optimalTilt v * x^2))]
  simp_rw [integral_exp_sq _ hv]
  rw [← exp_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private theorem exponent_identity (a k : ℝ) {v : ℝ} (hv : 0 < v) :
    a*log v/2 + (v-1)*k/2 - Radial.optimalTilt v*Radial.radiusAt a k v =
      -Radial.energy a k v/2 := by
  unfold Radial.optimalTilt Radial.radiusAt Radial.energy
  field_simp
  ring

/-- A real Gaussian probability bound at every dimension and displacement.
Here `normSq m/L` is the scaled squared bias and `d/L` the dimension ratio. -/
theorem upper_tail [Nonempty ι] (m : ι → ℝ) {L u : ℝ} (hL : 0 < L) (hu : 0 < u) :
    let a := (Fintype.card ι : ℝ)/L
    let k := normSq m/L
    (law m).real {x | L * Radial.upperRadius a k u ≤ normSq x} ≤ exp (-L*u) := by
  dsimp only
  let a := (Fintype.card ι : ℝ)/L
  let k := normSq m/L
  have ha : 0 < a := div_pos (by exact_mod_cast Fintype.card_pos) hL
  have hk : 0 ≤ k := div_nonneg (normSq_nonneg m) hL.le
  let v := Radial.upperParam a k u
  obtain ⟨hv, he⟩ := Radial.upper_spec ha hk hu
  change 1 < v at hv
  change Radial.energy a k v = 2*u at he
  have hv0 : 0 < v := by linarith
  let h := Radial.optimalTilt v
  have hh : 0 < h := by
    have := (inv_lt_one₀ hv0).mpr hv
    dsimp [h, Radial.optimalTilt]
    linarith
  let w := Radial.upperRadius a k u
  let ψ := (Fintype.card ι : ℝ)*log v/2 + (v-1)*normSq m/2
  have hm : ∫ x, exp (h * normSq x) ∂law m = exp ψ :=
    quadratic_moment m (v := ⟨v,hv0.le⟩) (by exact_mod_cast hv0)
  have hi : Integrable (fun x => exp (h * normSq x)) (law m) := by
    by_contra hn
    rw [integral_undef hn] at hm
    exact (exp_pos ψ).ne' hm.symm
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (μ := law m) (f := fun x => exp (h*normSq x)) (ae_of_all _ fun _ => (exp_pos _).le) hi
    (exp (h*(L*w)))
  rw [hm] at hmk
  have hs : {x : ι → ℝ | L*w ≤ normSq x} ⊆ {x | exp (h*(L*w)) ≤ exp (h*normSq x)} :=
    fun _ hx => exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hh.le)
  have hψ : ψ - h*(L*w) = -L*u := by
    have haL : L*a = Fintype.card ι := by dsimp [a]; field_simp
    have hkL : L*k = normSq m := by dsimp [k]; field_simp
    change Radial.energy a k v = 2*u at he
    change (Fintype.card ι : ℝ)*log v/2 + (v-1)*normSq m/2 -
      Radial.optimalTilt v*(L*Radial.radiusAt a k v) = -L*u
    rw [← haL, ← hkL]
    have hid := exponent_identity a k hv0
    rw [he] at hid
    linear_combination L*hid
  calc
    (law m).real {x | L*w ≤ normSq x} ≤ _ := measureReal_mono hs
    _ ≤ exp ψ / exp (h*(L*w)) := (le_div_iff₀ (exp_pos _)).mpr (by simpa [mul_comm] using hmk)
    _ = exp (-L*u) := by rw [← exp_sub, hψ]

/-- Markov at a negative optimal tilt controls the entire lower tail, down to
zero. This is the second side of the finite-sample pivot in the supplement. -/
theorem lower_tail (m : ι → ℝ) {a k L u v : ℝ}
    (ha : L*a = Fintype.card ι) (hk : L*k = normSq m) (hv0 : 0 < v) (hv : v < 1)
    (he : Radial.energy a k v = 2*u) :
    (law m).real {x | normSq x ≤ L * Radial.radiusAt a k v} ≤ exp (-L*u) := by
  let h := Radial.optimalTilt v
  let ψ := (Fintype.card ι : ℝ)*log v/2 + (v-1)*normSq m/2
  let w := Radial.radiusAt a k v
  have hh : h < 0 := by
    dsimp [h,Radial.optimalTilt]
    linarith [(one_lt_inv₀ hv0).mpr hv]
  have hm : ∫ x, exp (h*normSq x) ∂law m = exp ψ :=
    quadratic_moment m (v := ⟨v,hv0.le⟩) (by exact_mod_cast hv0)
  have hi : Integrable (fun x => exp (h*normSq x)) (law m) := by
    by_contra hn
    rw [integral_undef hn] at hm
    exact (exp_pos _).ne' hm.symm
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := law m) (f := fun x => exp (h*normSq x))
    (ae_of_all _ fun _ => (exp_pos _).le) hi (exp (h*(L*w)))
  rw [hm] at hmk
  have he' : ψ-h*(L*w) = -L*u := by
    dsimp only [ψ,h,w]
    rw [← ha, ← hk]
    have hid := exponent_identity a k hv0
    rw [he] at hid
    linear_combination L*hid
  have hs : {x : ι → ℝ | normSq x ≤ L*w} ⊆ {x | exp (h*(L*w)) ≤ exp (h*normSq x)} :=
    fun _ hx => exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx hh.le)
  calc
    _ ≤ _ := measureReal_mono hs
    _ ≤ exp ψ / exp (h*(L*w)) := (le_div_iff₀ (exp_pos _)).mpr (by simpa [mul_comm] using hmk)
    _ = exp (-L*u) := by rw [← exp_sub,he']

/-- Two-sided exponential bound for the actual noncentral cost, including the
point at squared length zero. No asymptotic approximation enters this result. -/
theorem cost_tail [Nonempty ι] (m : ι → ℝ) {L u : ℝ} (hL : 0 < L) (hu : 0 < u) :
    let a := (Fintype.card ι : ℝ)/L
    let k := normSq m/L
    (law m).real {x | u ≤ Radial.rate a k (normSq x/L)} ≤ 2*exp (-L*u) := by
  dsimp only
  let a := (Fintype.card ι : ℝ)/L
  let k := normSq m/L
  have ha : 0 < a := div_pos (by exact_mod_cast Fintype.card_pos) hL
  have hk : 0 ≤ k := div_nonneg (normSq_nonneg m) hL.le
  obtain ⟨v,hv,hv',he⟩ := Radial.exists_lower ha hk hu
  let V := Radial.upperParam a k u
  obtain ⟨hV,hE⟩ := Radial.upper_spec ha hk hu
  change 1 < V at hV
  change Radial.energy a k V = _ at hE
  have hlo := lower_tail m (a := a) (k := k) (L := L) (by dsimp [a]; field_simp)
    (by dsimp [k]; field_simp) hv hv' he
  have hhi := upper_tail m hL hu
  let low := L*Radial.radiusAt a k v
  let high := L*Radial.radiusAt a k V
  have hlpos : 0 < low := by dsimp [low,Radial.radiusAt]; positivity
  have hs : {x : ι → ℝ | u ≤ Radial.rate a k (normSq x/L)} ⊆
      {x | normSq x ≤ low} ∪ {x | high ≤ normSq x} := by
    intro x hx
    change u ≤ Radial.rate a k (normSq x/L) at hx
    by_cases h : normSq x ≤ low
    · exact Or.inl h
    · right
      have hw : 0 < normSq x/L := div_pos (hlpos.trans (lt_of_not_ge h)) hL
      obtain ⟨s,hsp,hx'⟩ := Radial.exists_radial_param ha hk hw
      rw [← hx', Radial.rate_at_root ha hk hsp] at hx
      have hvs : v < s := by
        apply lt_of_not_ge
        intro hs
        have hle := (Radial.radiusAt_strictMono ha hk).monotoneOn hsp.le hv.le hs
        rw [hx'] at hle
        exact h (by simpa [low,mul_comm] using (div_le_iff₀ hL).mp hle)
      have hs1 : 1 < s := by
        by_contra! hle
        have := Radial.energy_strictAnti ha hk ⟨hv,hv'.le⟩ ⟨hsp,hle⟩ hvs
        linarith
      have hVs : V ≤ s := by
        by_contra! hle
        have := Radial.energy_strictMono ha hk hs1.le hV.le hle
        linarith
      have hle := (Radial.radiusAt_strictMono ha hk).monotoneOn (zero_lt_one.trans hV).le hsp.le hVs
      rw [hx'] at hle
      simpa [high,mul_comm] using (le_div_iff₀ hL).mp hle
  calc
    _ ≤ _ := measureReal_mono hs
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := (add_le_add hlo hhi).trans_eq (by ring)

end
end ConfidenceBalls.GaussianNorm
