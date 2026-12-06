module

public import ConfidenceBalls.TraceQuantileDensity
public import ConfidenceBalls.TraceTails

/-! Dimension-free estimates for the coordinates of a tilted quadratic
form. Large entropy contributions can be confined to a fixed Gaussian
interval around a root of the centered polynomial. -/

@[expose] public section

namespace ConfidenceBalls.TraceQuantile

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

noncomputable section

def coordCost (v m : ℝ) := Radial.energy 1 (m^2) v/2
def coeff (v : ℝ) := (v-1)/2

theorem coordCost_nonneg {v : ℝ} (hv : 1 ≤ v) (m : ℝ) : 0 ≤ coordCost v m := by
  dsimp [coordCost,Radial.energy]
  have hl := log_le_sub_one_of_pos (zero_lt_one.trans_le hv)
  nlinarith only [hl,mul_nonneg (sq_nonneg m) (sq_nonneg (v-1))]

private theorem log_sqrt_cost {v : ℝ} (hv : 1 ≤ v) :
    (√v-1)^2 ≤ v-1-log v := by
  have hp := zero_lt_one.trans_le hv
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
  rw [log_sqrt hp.le] at h
  nlinarith only [h,sq_sqrt hp.le]

theorem coeff_sq_cost {v : ℝ} (hv : 1 ≤ v) (m : ℝ) :
    (coeff v)^2 ≤ 2*v*coordCost v m := by
  have hp := zero_lt_one.trans_le hv
  have hs : 1 ≤ √v := (one_le_sqrt).mpr hv
  have hab : (√v+1)^2 ≤ 4*v := by nlinarith only [sq_sqrt hp.le,sq_nonneg (√v-1),hv]
  have hid : (v-1)^2=(√v-1)^2*(√v+1)^2 := by
    conv_lhs => rw [← sq_sqrt hp.le]
    ring
  have hst := mul_le_mul_of_nonneg_left hab (sq_nonneg (√v-1))
  have hsl := mul_le_mul_of_nonneg_right (log_sqrt_cost hv) (show 0≤4*v by positivity)
  have he := mul_nonneg hp.le (mul_nonneg (sq_nonneg m) (sq_nonneg (v-1)))
  dsimp [coeff,coordCost,Radial.energy]
  nlinarith only [hid,hst,hsl,he]

private theorem mean_sq_cost {v : ℝ} (hv : 1 ≤ v) (m : ℝ) :
    (coeff v)^2*m^2 ≤ coordCost v m/2 := by
  dsimp [coeff,coordCost,Radial.energy]
  nlinarith only [log_le_sub_one_of_pos (zero_lt_one.trans_le hv)]

theorem coord_variance {v : ℝ} (hv : 1 ≤ v) (m : ℝ) :
    (coeff v)^2*(1+2*(√v*m)^2) ≤ 3*v*coordCost v m := by
  rw [mul_pow,sq_sqrt (zero_le_one.trans hv)]
  nlinarith only [coeff_sq_cost hv m,mul_le_mul_of_nonneg_left (mean_sq_cost hv m) (zero_le_one.trans hv)]

theorem big_weight {v : ℝ} (hv : 1 ≤ v) {m : ℝ} (hw : 1 ≤ coeff v) :
    coeff v ≤ 6*coordCost v m := by
  have hvw : v=1+2*coeff v := by unfold coeff; ring
  have h' : (coeff v)^2 ≤ (6*coordCost v m)*coeff v := by
    nlinarith only [coeff_sq_cost hv m, mul_nonneg (sub_nonneg.mpr hw) (coordCost_nonneg hv m),hvw,
      show 2*v*coordCost v m=2*(1+2*coeff v)*coordCost v m from by rw [← hvw]]
  rw [sq] at h'
  exact le_of_mul_le_mul_right h' (zero_lt_one.trans_le hw)

def root (M : ℝ) := if M < 0 then -√(1+M^2) else √(1+M^2)

theorem root_sq (M : ℝ) : (root M)^2=1+M^2 := by
  unfold root
  split_ifs <;> simp [sq_sqrt (by positivity : 0≤1+M^2)]

theorem root_close (M : ℝ) : |root M-M| ≤ 1 := by
  have hs : |M| ≤ √(1+M^2) := (le_sqrt (abs_nonneg _) (by positivity)).mpr (by rw [sq_abs]; linarith)
  have ht : √(1+M^2) ≤ 1+|M| := (sqrt_le_left (by positivity)).mpr (by nlinarith [sq_abs M,abs_nonneg M])
  unfold root
  split_ifs with h
  · rw [abs_of_neg h] at hs ht
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [abs_of_nonneg (le_of_not_gt h)] at hs ht
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem near_root {v m z δ : ℝ} (hv : 1 ≤ v) (hbig : 1 ≤ coeff v)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hz : |z-root (√v*m)| ≤ δ) :
    |coeff v*(z^2-(1+(√v*m)^2))| ≤ 40*δ*coordCost v m := by
  let t := root (√v*m)
  let M := √v*m
  let w := coeff v
  let e := coordCost v m
  have hw : 0 ≤ w := zero_le_one.trans hbig
  have hE : 0 ≤ e := coordCost_nonneg hv m
  have hW : w≤6*e := big_weight hv hbig
  have hM : 2*w*|M| ≤ v+w^2*m^2 := by
    have hh := sq_nonneg (√v - w*|m|)
    dsimp [M]
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    nlinarith only [hh,sq_sqrt (zero_le_one.trans hv),sq_abs m,
      show (w*|m|)^2=w^2*m^2 by rw [mul_pow,sq_abs]]
  have ht : |t|≤1+|M| := by
    have h := abs_add_le (t-M) M
    rw [sub_add_cancel] at h
    linarith [root_close M]
  have hzt : |z+t| ≤ δ+2*|t| := by
    have h := abs_add_le (z-t) (t+t)
    rw [show z-t+(t+t)=z+t by ring] at h
    linarith [abs_add_le t t]
  have hf : z^2-(1+M^2)=(z-t)*(z+t) := by
    rw [← root_sq M]
    dsimp [t,M]
    ring
  have hvw : v=1+2*w := by dsimp [w,coeff];ring
  have hs : w*(δ+2*|t|) ≤ 40*e := by
    nlinarith only [mul_le_mul_of_nonneg_left ht hw,mul_le_mul_of_nonneg_left hδ1 hw,
      hW,hM,mean_sq_cost hv m,hvw,hbig,hE]
  change |w*(z^2-(1+M^2))| ≤ _
  rw [hf,abs_mul,abs_mul,abs_of_nonneg hw]
  calc
    _ ≤ w*(δ*(δ+2*|t|)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hz hzt (abs_nonneg _) hδ) hw
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hs hδ]

end
end ConfidenceBalls.TraceQuantile
