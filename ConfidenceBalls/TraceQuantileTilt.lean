module

public import ConfidenceBalls.Spectral
public import ConfidenceBalls.GaussianPower

/-! Calibration of exponential tilts for the squared norm of a displaced
Gaussian with arbitrary covariance eigenvalues. The coordinate means are
in standard-deviation units. The constant b accounts for displacement on
the covariance kernel. -/

@[expose] public section

namespace ConfidenceBalls.TraceQuantile

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

def admissible (a : ι → ℝ) (h : ℝ) := 0 < h ∧ ∀ i, 0 < 1-2*h*a i
def factor (a : ι → ℝ) (h : ℝ) (i : ι) := (1-2*h*a i)⁻¹
def energy (a m : ι → ℝ) (h : ℝ) := ∑ i, Radial.energy 1 ((m i)^2) (factor a h i)/2
def center (a m : ι → ℝ) (h : ℝ) := ∑ i, a i*Radial.radiusAt 1 ((m i)^2) (factor a h i)
def bound (a m : ι → ℝ) (b L : ℝ) := sInf {x | ∃ h, admissible a h ∧ b+(L+Spectral.logMoment a m h)/h=x}

def quantile (a m : ι → ℝ) (b L : ℝ) :=
  sInf {r : ℝ | 0 ≤ r ∧ (GaussianNorm.law m).real {x | r < b+Spectral.squared a x} ≤ exp (-L)}

omit [Fintype ι] in
theorem factor_pos {a : ι → ℝ} {h : ℝ} (hd : ∀ i, 0 < 1-2*h*a i) (i : ι) :
    0 < factor a h i := inv_pos.mpr (hd i)

omit [Fintype ι] in
theorem factor_ge_one {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {h : ℝ} (hh : 0 ≤ h)
    (hd : ∀ i, 0 < 1-2*h*a i) (i : ι) : 1 ≤ factor a h i :=
  (one_le_inv₀ (hd i)).mpr (by nlinarith [mul_nonneg hh (ha i)])

private theorem coord_nonneg {v m : ℝ} (hv : 0 < v) : 0 ≤ Radial.energy 1 (m^2) v/2 := by
  unfold Radial.energy
  linarith [log_le_sub_one_of_pos hv,mul_nonneg (sq_nonneg m) (sq_nonneg (v-1))]

/-- At every positive level an interior tilt attains the entropy equation.
The construction applies to any nonzero nonnegative spectrum. -/
theorem exists_tilt (a m : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hA : ∃ i, 0 < a i)
    {L : ℝ} (hL : 0 < L) :
    ∃ h, admissible a h ∧ energy a m h = L := by
  classical
  obtain ⟨i,hi⟩ := hA
  obtain ⟨j,_,hj⟩ := (Finset.univ : Finset ι).exists_max_image a ⟨i,Finset.mem_univ _⟩
  have hj0 : 0 < a j := hi.trans_le (hj i (Finset.mem_univ _))
  obtain ⟨v,hv,_⟩ := Radial.existsUnique_upper zero_lt_one (sq_nonneg (m j)) hL
  have hv0 : 0 < v := zero_lt_one.trans hv.1
  let t := Radial.optimalTilt v
  have ht : 0 < t := by
    dsimp [t,Radial.optimalTilt]
    linarith [(inv_lt_one₀ hv0).mpr hv.1]
  let H := t/a j
  have hH : 0 < H := div_pos ht hj0
  have hHa : H*a j=t := div_mul_cancel₀ _ hj0.ne'
  have hdom (s : ℝ) (hs : s ∈ Icc 0 H) (i : ι) : 0 < 1-2*s*a i := by
    have hh := mul_le_mul hs.2 (hj i (Finset.mem_univ _)) (ha i) hH.le
    rw [hHa] at hh
    linarith [Radial.optimalTilt_lt hv0]
  have hcont : ContinuousOn (energy a m) (Icc 0 H) := by
    unfold energy factor Radial.energy
    fun_prop (disch := intro s hs; first | exact (hdom s hs _).ne' | exact (inv_ne_zero (hdom s hs _).ne'))
  have hzero : energy a m 0 = 0 := by simp [energy,factor,Radial.energy]
  have hhj : factor a H j = v := by
    unfold factor
    rw [show 2*H*a j = 2*t by rw [mul_assoc,hHa]]
    dsimp [t,Radial.optimalTilt]
    rw [show 1-2*((1-v⁻¹)/2)=v⁻¹ by ring,inv_inv]
  have hmax : L ≤ energy a m H := by
    have hn := Finset.single_le_sum (s := Finset.univ) (f := fun i => Radial.energy 1 ((m i)^2) (factor a H i)/2)
      (fun i _ => coord_nonneg (factor_pos (hdom H ⟨hH.le,le_rfl⟩) i)) (Finset.mem_univ j)
    rw [hhj,hv.2] at hn
    dsimp [energy]
    linarith
  obtain ⟨h,hh,he⟩ := intermediate_value_Icc hH.le hcont
    (show L ∈ Icc (energy a m 0) (energy a m H) from ⟨hzero.symm ▸ hL.le,hmax⟩)
  refine ⟨h,⟨lt_of_le_of_ne hh.1 ?_,hdom h hh⟩,he⟩
  rintro rfl
  linarith

private theorem to_tilt (a m : ι → ℝ) (k h : ℝ) (hd : ∀ i, 0 < 1-2*k*a i) :
    k*center a m h - Spectral.logMoment a m k =
      ∑ i, Radial.tilt 1 ((m i)^2) (Radial.radiusAt 1 ((m i)^2) (factor a h i)) (k*a i) := by
  unfold center Spectral.logMoment Radial.tilt
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show 2*(k*a i)=2*k*a i by ring]
  have hid : 1/(1-2*k*a i)-1=2*k*a i/(1-2*k*a i) := by
    field_simp [(hd i).ne']
    ring
  rw [hid]
  ring

theorem tilt_identity (a m : ι → ℝ) {h : ℝ} (hd : ∀ i, 0 < 1-2*h*a i) :
    h*center a m h - Spectral.logMoment a m h = energy a m h := by
  rw [to_tilt _ _ _ _ hd]
  apply Finset.sum_congr rfl
  intro i _
  have hs : Radial.optimalTilt (factor a h i)=h*a i := by
    dsimp [Radial.optimalTilt,factor]
    rw [inv_inv]; ring
  rw [← hs]
  exact Radial.tilt_at_root (factor_pos hd i)

theorem supporting_bound (a m : ι → ℝ) {h k : ℝ} (hd : ∀ i, 0 < 1-2*h*a i)
    (kd : ∀ i, 0 < 1-2*k*a i) :
    k*center a m h - Spectral.logMoment a m k ≤ energy a m h := by
  rw [to_tilt _ _ _ _ kd]
  apply Finset.sum_le_sum
  intro i _
  exact (Radial.tilt_greatest zero_lt_one (sq_nonneg _) (factor_pos hd i)).2
    ⟨k*a i,by change k*a i<1/2; linarith [kd i],rfl⟩

theorem bound_eq_center (a m : ι → ℝ) (b : ℝ) {L h : ℝ} (hh : admissible a h)
    (he : energy a m h=L) : bound a m b L = b+center a m h := by
  have hid := tilt_identity a m hh.2
  rw [he] at hid
  let T := {x | ∃ k, admissible a k ∧ b+(L+Spectral.logMoment a m k)/k=x}
  have hm : b+center a m h ∈ T := ⟨h,hh,by rw [add_right_inj,div_eq_iff hh.1.ne']; linarith⟩
  refine IsLeast.csInf_eq ⟨hm,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  apply add_le_add_right
  apply (le_div_iff₀ hk.1).mpr
  linarith [supporting_bound a m hh.2 hk.2]

theorem logMoment_nonneg {a m : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {h : ℝ} (hh : admissible a h) :
    0 ≤ Spectral.logMoment a m h := by
  apply Finset.sum_nonneg
  intro i _
  have hle : 1-2*h*a i ≤ 1 := by nlinarith [mul_nonneg hh.1.le (ha i)]
  have hl := log_nonpos (hh.2 i).le hle
  have hi := factor_ge_one ha hh.1.le hh.2 i
  change 1 ≤ (1-2*h*a i)⁻¹ at hi
  rw [one_div]
  positivity [sub_nonneg.mpr hi,neg_nonneg.mpr hl]

theorem scaled_bound (a m : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hA : ∃ i, 0 < a i) {b L p : ℝ}
    (hb : 0 ≤ b) (hL : 0 < L) (hp : 0 < p) (hp' : p ≤ 1) :
    p*bound a m b L ≤ bound a m b (p*L) := by
  obtain ⟨h,hh,he⟩ := exists_tilt a m ha hA (mul_pos hp hL)
  have heq := bound_eq_center a m b hh he
  rw [heq]
  have hcan : bound a m b L ≤ b+(L+Spectral.logMoment a m h)/h := by
    obtain ⟨k,hk,hek⟩ := exists_tilt a m ha hA hL
    rw [bound_eq_center a m b hk hek]
    apply add_le_add_right
    apply (le_div_iff₀ hh.1).mpr
    linarith [supporting_bound a m hk.2 hh.2]
  apply (mul_le_mul_of_nonneg_left hcan hp.le).trans
  have hid := tilt_identity a m hh.2
  have hK := logMoment_nonneg (m := m) ha hh
  have hbB := mul_le_mul_of_nonneg_right hp' hb
  have hKK := mul_le_mul_of_nonneg_right hp' hK
  calc
    _ = p*b+(p*L+p*Spectral.logMoment a m h)/h := by ring
    _ ≤ b+(p*L+Spectral.logMoment a m h)/h := by gcongr <;> linarith [hh.1]
    _ = _ := by rw [add_right_inj,div_eq_iff hh.1.ne']; linarith

end
end ConfidenceBalls.TraceQuantile
