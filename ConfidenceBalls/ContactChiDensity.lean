module

public import ConfidenceBalls.ContactChiShell

/-! A uniform lower density for the chi-square law throughout every
fixed-width central-limit window. A comparison with the mode and a
central probability bound suffice for all integer degrees of freedom. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

private theorem chi_log_ratio {d x y : ℝ} (hx : 0<x) (hy : 0<y) :
    gammaPDFReal (d/2) (1/2) y=
      exp (((d-2)/2)*log (y/x)-(y-x)/2)*gammaPDFReal (d/2) (1/2) x := by
  simp only [gammaPDFReal,ite_eq_left hx.le,ite_eq_left hy.le,log_div hy.ne' hx.ne',
    rpow_def_of_pos hy,rpow_def_of_pos hx]
  have h : exp (log y*(d/2-1))*exp (-(1/2*y)) = exp ((d-2)/2*(log y-log x)-(y-x)/2)*
      (exp (log x*(d/2-1))*exp (-(1/2*x))) := by simp only [← exp_add];congr 1;ring
  linear_combination ((1/2:ℝ)^(d/2)/Gamma (d/2))*h

private theorem chi_mode_upper {d : ℝ} (hd : 2<d) (y : ℝ) :
    gammaPDFReal (d/2) (1/2) y≤gammaPDFReal (d/2) (1/2) (d-2) := by
  have hm:=sub_pos.mpr hd
  have ha : 0<d/2:=by linarith
  by_cases hy : 0<y
  · rw [chi_log_ratio hm hy]
    apply mul_le_of_le_one_left (gammaPDFReal_nonneg ha (by norm_num) _)
    apply exp_le_one_iff.mpr
    have hh:=mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hm)) (show 0≤(d-2)/2 by linarith)
    have he : (d-2)/2*(y/(d-2)-1)=(y-(d-2))/2:=by field_simp [hm.ne']
    linarith only [hh,he]
  · have hb : gammaPDFReal (d/2) (1/2) y=0:=by
      rcases lt_or_eq_of_le (le_of_not_gt hy) with h|rfl
      · simp [gammaPDFReal,not_le_of_gt h]
      · simp [gammaPDFReal,zero_rpow (show d/2-1≠0 by linarith)]
    rw [hb];exact gammaPDFReal_nonneg ha (by norm_num) _

private theorem chi_mode_comparison {d D x : ℝ} (hd : 2<d) (hD : 0≤D) (hds : 2*D≤√d)
    (hx : |x-d|≤D*√d) :
    gammaPDFReal (d/2) (1/2) (d-2) ≤ exp ((D+2)^2)*gammaPDFReal (d/2) (1/2) x := by
  have hd' : 0<d:=by linarith
  have hm : 0<d-2:=by linarith
  have sqd:=sq_sqrt hd'.le
  have hlow : d/2≤x:=by nlinarith only [(abs_le.mp hx).1,mul_le_mul_of_nonneg_right hds (sqrt_nonneg d),sqd]
  have xp : 0<x:=by linarith
  rw [chi_log_ratio xp hm]
  apply mul_le_mul_of_nonneg_right _ (gammaPDFReal_nonneg (by positivity) (by norm_num) _)
  apply exp_le_exp.mpr
  have hs : 1≤√d:=by nlinarith only [sqd,sqrt_nonneg d,hd]
  have h₁ : |x-(d-2)|≤(D+2)*√d:=by
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith only [hx.1,hx.2,hs,sqrt_nonneg d]
  have h₂ := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by linarith : 0≤D+2) (sqrt_nonneg _))).mpr h₁
  rw [sq_abs,mul_pow,sqd] at h₂
  have hh:=mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hm xp)) (show 0≤(d-2)/2 by linarith)
  have he : (d-2)/2*((d-2)/x-1)-((d-2)-x)/2=(x-(d-2))^2/(2*x):=by field_simp;ring
  have h₃ : (x-(d-2))^2/(2*x)≤(D+2)^2:=(div_le_iff₀ (by positivity)).mpr (h₂.trans (by gcongr;linarith))
  linarith only [hh,he,h₃]

def chiDensityFloor (D : ℝ):=(1/2)/(2*chiWidth*exp ((D+2)^2))

theorem chiDensityFloor_pos (D : ℝ) : 0<chiDensityFloor D := by
  unfold chiDensityFloor
  have :=chiWidth_pos
  positivity

theorem chi_local_density {d : ℕ} (hd : 2<d) {D x : ℝ} (hD : 0≤D) (hs : 2*D≤√(d:ℝ))
    (hx : |x-(d:ℝ)|≤D*√(d:ℝ)) :
    chiDensityFloor D/√(d:ℝ)≤gammaPDFReal ((d:ℝ)/2) (1/2) x := by
  let R:=chiWidth*√(d:ℝ)
  let a:=(d:ℝ)/2
  have hd' : (2:ℝ)<(d:ℝ):=by exact_mod_cast hd
  have hR : 0<R:=mul_pos chiWidth_pos (sqrt_pos.mpr (by linarith))
  have ha : 0<a:=by dsimp only [a];linarith
  let I:=Icc ((d:ℝ)-R) ((d:ℝ)+R)
  have hi : {z : ℝ | |z-(d:ℝ)|≤R}=I:=by ext z;simp only [mem_ofPred_eq,abs_le,mem_Icc,I];constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
  have hprob:=chi_central_mass (d:=d) (by omega)
  change 1/2≤(gammaMeasure a (1/2)).real {z : ℝ | |z-(d:ℝ)|≤R} at hprob
  rw [hi] at hprob
  let M:=exp ((D+2)^2)*gammaPDFReal a (1/2) x
  have hp : 0≤M:=mul_nonneg (exp_nonneg _) (gammaPDFReal_nonneg ha (by norm_num) _)
  have hb (y : ℝ) : gammaPDFReal a (1/2) y≤M:=(chi_mode_upper hd' y).trans (chi_mode_comparison hd' hD hs hx)
  have hg : gammaMeasure a (1/2)≤ENNReal.ofReal M•volume:=by
    rw [gammaMeasure,←withDensity_const]
    apply withDensity_mono
    exact ae_of_all _ fun y=>ENNReal.ofReal_le_ofReal (hb y)
  have hvol : volume I=ENNReal.ofReal (2*R):=by rw [Real.volume_Icc,show (d:ℝ)+R-((d:ℝ)-R)=2*R by ring]
  have hu:=hg I
  change _≤ENNReal.ofReal M*volume I at hu
  rw [hvol,←ENNReal.ofReal_mul hp] at hu
  have hh:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  have hfinal : 1/2≤M*(2*R):=hprob.trans hh
  unfold chiDensityFloor
  rw [div_div]
  apply (div_le_iff₀ (by have :=chiWidth_pos;positivity)).mpr
  change 1/2≤gammaPDFReal a (1/2) x*(2*chiWidth*exp ((D+2)^2)*√(d:ℝ))
  convert hfinal using 1; dsimp only [M,R]; ring

end
end ConfidenceBalls.Contact
