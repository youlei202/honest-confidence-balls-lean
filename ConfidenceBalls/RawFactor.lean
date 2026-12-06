module

public import ConfidenceBalls.RawRowComparison

/-! Uniform numerical bounds on the two frequency contributions, including
the logarithmic Gaussian determinant and the far-frequency remainder. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

theorem log_lower_near_one {w x : ℝ} (hw : 0≤w) (hw' : w≤1/2) (hx : 1-w≤x) :
    -log x≤2*w := by
  have hp : 0<1-w := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have he : (1-w)⁻¹≤1+2*w := by
    rw [← one_div,div_le_iff₀ hp]
    nlinarith only [mul_nonneg hw (show 0≤1-2*w by linarith)]
  linarith only [log_le_log hp hx,h,he]

/-- With the indicated cutoffs the entire far-frequency contribution
is below exp(-L) despite the growing dimension. -/
theorem far_exponent {d : ℕ} {D L r v H : ℝ} (_hD : 0≤D) (hL : 0<L)
    (hd : (d:ℝ)≤D*L) (hr : 0<r) (hr' : r≤1/8) (hDr : 24*D*r≤1)
    (hv : r^4≤v) (hH : L≤r^2*H) :
    (d:ℝ)*log (2/v)/2-H/4≤-L := by
  have hr₄ : 0<r^4 := pow_pos hr _
  have hv' := hr₄.trans_le hv
  have hlog : log (2/v)≤6/r := by
    rw [log_div (by norm_num) hv'.ne']
    have hl := log_le_log hr₄ hv
    rw [log_pow] at hl
    have hh := log_le_self (inv_nonneg.mpr hr.le)
    rw [log_inv,← one_div] at hh
    have h₀ : (1:ℝ)≤1/r := (le_div_iff₀ hr).2 (by linarith)
    norm_num at hl
    rw [show 6/r=6*(1/r) by ring]
    linarith only [hl,hh,h₀,log_le_self (by norm_num : (0:ℝ)≤2)]
  have he := (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d)).trans
    (mul_le_mul_of_nonneg_right hd (by positivity : 0≤6/r))
  have hg : D*L*(6/r)/2≤ (L/r^2)/8 := by
    field_simp [hr.ne']
    nlinarith only [hDr]
  have hL' := (div_le_iff₀ (pow_pos hr 2)).mpr (by linarith only [hH] : L≤H*r^2)
  have he' : L≤L/r^2/8 := by
    have hh : 8*r^2≤1 := by nlinarith [mul_le_mul hr' hr' hr.le (by norm_num : (0:ℝ)≤1/8)]
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<8),le_div_iff₀ (pow_pos hr 2)]
    nlinarith only [mul_le_mul_of_nonneg_left hh hL.le]
  linarith only [he,hg,hL',he']

/-- The factor differs from one only through the transform error, the
loss of characteristic decay, and the explicit negligible tail. -/
theorem rowFactor_bound {d : ℕ} {D L e c r v H A w : ℝ}
    (hD : 0≤D) (hL : 0<L) (hd : (d:ℝ)≤D*L) (hr : 0<r) (hr' : r≤1/8)
    (hDr : 24*D*r≤1) (hv : r^4≤v) (hH : L≤r^2*H)
    (hw : 0≤w) (hw' : w≤1/2) (hc : 1-w≤v+c) :
    rowFactor d e c v H A≤exp ((e+v)/2*A^2+(d:ℝ)*w+exp (-L)) := by
  have hl := log_lower_near_one hw hw' hc
  have hf := far_exponent hD hL hd hr hr' hDr hv hH
  have hlo : -(d:ℝ)*log (v+c)/2≤(d:ℝ)*w := by nlinarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d : (0:ℝ)≤d)]
  have he : 1≤exp ((d:ℝ)*w) := one_le_exp (mul_nonneg (Nat.cast_nonneg _) hw)
  have hadd : exp (-(d:ℝ)*log (v+c)/2)+exp ((d:ℝ)*log (2/v)/2-H/4)≤
      exp ((d:ℝ)*w)*exp (exp (-L)) := by
    apply (add_le_add (exp_le_exp.mpr hlo) (exp_le_exp.mpr hf)).trans
    calc
      _≤exp ((d:ℝ)*w)*(1+exp (-L)) := by nlinarith only [mul_le_mul_of_nonneg_right he (exp_nonneg (-L))]
      _≤_ := mul_le_mul_of_nonneg_left ((add_comm _ _).trans_le (add_one_le_exp _)) (exp_nonneg _)
  rw [rowFactor,exp_add,exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left hadd (exp_nonneg _)

end ConfidenceBalls.Raw
