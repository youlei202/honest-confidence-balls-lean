module

public import ConfidenceBalls.ContactAngularMeasure

/-! On a fixed-probability rectangle in tilted coordinates the
spherical likelihood loses only a bounded factor from its optimum. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

def axialCosine (x y : ℝ):=x/√(x^2+y)

theorem angular_rectangle {k : ℕ} (hk : chiWidth≤√(k:ℝ)) {t z Y : ℝ} (ht : 0≤t)
    (hz : z∈Ioc (0:ℝ) 1) (hY : |Y-(k:ℝ)|≤chiWidth*√(k:ℝ)) :
    let d:=(k:ℝ)+1
    let m:=cosineAt t
    let q:=1-m^2
    let p:=(z+√d*m,q*Y)
    d*Angular.envelope 1 t-t*(5+chiWidth)/2≤d*t*axialCosine p.1 p.2+axisLog k (√d*m) q p := by
  dsimp only
  let d:=(k:ℝ)+1
  let s:=√d
  let m:=cosineAt t
  let q:=1-m^2
  let x:=m+z/s
  let y:=q*Y/d
  obtain ⟨hm,hm',hq,hstat,henv⟩:=cosine_stationary ht
  change 0≤m at hm
  change m<1 at hm'
  change 0<q at hq
  change t*q=m at hstat
  have hq1 : q≤1:=by dsimp only [q];linarith only [sq_nonneg m]
  have hlog:=log_nonpos hq.le hq1
  have hd : 0<d:=by dsimp only [d];positivity
  have hs : 0<s:=sqrt_pos.mpr hd
  have hs' : 1≤s:=by dsimp [s,d];exact (one_le_sqrt.mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) k]))
  have hs2 : s^2=d:=sq_sqrt hd.le
  have hc:=chiWidth_pos
  have hY0 : 0≤Y:=by nlinarith only [(abs_le.mp hY).1,mul_le_mul_of_nonneg_right hk (sqrt_nonneg (k:ℝ)),sq_sqrt (Nat.cast_nonneg k)]
  have hxpos : 0<x:=add_pos_of_nonneg_of_pos hm (div_pos hz.1 hs)
  have hypos : 0≤y:=div_nonneg (mul_nonneg hq.le hY0) hd.le
  have hsum : 0<x^2+y:=add_pos_of_pos_of_nonneg (sq_pos_of_pos hxpos) hypos
  have hrest : |Y-d|≤(chiWidth+1)*s:=by
    have hsk : √(k:ℝ)≤s:=sqrt_le_sqrt (by dsimp [d];linarith)
    have hcap:=mul_le_mul_of_nonneg_left hsk hc.le
    rw [abs_le] at hY ⊢
    dsimp only [d]
    constructor <;> nlinarith only [hY.1,hY.2,hcap,hs']
  have hy : |y-q|≤(chiWidth+1)*(1/s):=by
    have he : y-q=q*(Y-d)/d:=by dsimp only [y];field_simp
    rw [he,abs_div,abs_of_pos hd,abs_mul,abs_of_pos hq]
    apply (div_le_iff₀ hd).mpr
    have hbound:=(mul_le_of_le_one_left (abs_nonneg (Y-d)) hq1).trans hrest
    apply hbound.trans_eq
    rw [←hs2];field_simp
  have hx : x-m∈Icc 0 (1/s):=by
    dsimp only [x];rw [add_sub_cancel_left];exact ⟨div_nonneg hz.1.le hs.le,div_le_div_of_nonneg_right hz.2 hs.le⟩
  have hraw:=angular_local_lower ht hm hm' hstat (one_div_nonneg.mpr hs.le) ((div_le_one hs).mpr hs') (show 0≤chiWidth+1 by linarith) hx hy hsum
  have hmul:=mul_le_mul_of_nonneg_left hraw hd.le
  have hrel : (q⁻¹-1)*q=t*m*q:=by
    have hh : 1-q=m^2:=by dsimp only [q];ring
    rw [sub_mul,inv_mul_cancel₀ hq.ne',one_mul,hh,mul_right_comm,hstat,sq]
  have hxrel : s*x=z+s*m:=by dsimp only [x];field_simp;ring
  have hyrel : d*y=q*Y:=by dsimp only [y];field_simp
  have hnorm : √((z+s*m)^2+q*Y)=s*√(x^2+y):=by
    rw [←hxrel,←hyrel,←hs2,mul_pow,←mul_add,sqrt_mul (sq_nonneg s),sqrt_sq hs.le]
  have hsinv : d*(1/s)^2=1:=by rw [←hs2];field_simp
  have hcos : axialCosine (z+s*m) (q*Y)=x/√(x^2+y):=by rw [axialCosine,hnorm,←hxrel];field_simp
  have hlinear : d*(t*x/√(x^2+y)-m*x+m^2/2+t*m*y/2)=
      d*t*axialCosine (z+s*m) (q*Y)+(-s*m)*(z+s*m)+(s*m)^2/2+(q⁻¹-1)*(q*Y)/2 := by
    rw [hcos,←hxrel,←mul_assoc (q⁻¹-1) q,hrel,mul_assoc (t*m) q,←hyrel]
    rw [←hs2];ring
  change d*Angular.envelope 1 t-t*(5+chiWidth)/2≤d*t*axialCosine (z+s*m) (q*Y)+axisLog k (s*m) q (z+s*m,q*Y)
  rw [henv,axisLog];change d*(t*m+1/2*log q)-t*(5+chiWidth)/2≤_
  have hpen : d*(t*m-t*(4+(chiWidth+1))*(1/s)^2/2)=d*(t*m)-t*(5+chiWidth)/2:=by linear_combination -(t*(5+chiWidth)/2)*hsinv
  rw [hpen,hlinear] at hmul
  dsimp only [d] at *
  linarith only [hmul,hlog]

end
end ConfidenceBalls.Contact
