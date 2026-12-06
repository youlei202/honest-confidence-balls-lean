module

public import ConfidenceBalls.ContactPlateauCorners

/-! Exact verification that the inner endpoints of the two published
plateau enclosures are strictly feasible everywhere in the peak box. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Diagnostic

open Matrix Real Set
open scoped Matrix

noncomputable section

def logLower (x : ℝ) :=
  let t := (x-1)/(x+1)
  2*(t+t^3/3+t^5/5)

theorem logLower_le {x : ℝ} (hx : 1≤x) : logLower x≤log x := by
  let t := (x-1)/(x+1)
  have hd : 0<x+1 := by linarith
  have ht : 0≤t := div_nonneg (by linarith) hd.le
  have ht' : t<1 := (div_lt_one hd).2 (by linarith)
  have he : (1+t)/(1-t)=x := by
    apply (div_eq_iff (by linarith : 1-t≠0)).2
    dsimp [t];field_simp;ring
  have H := sum_range_le_log_div ht ht' 3
  rw [he] at H
  norm_num [Finset.sum_range_succ] at H
  change 2*(t+t^3/3+t^5/5)≤log x
  linarith

def rootCode (f right : Bool) (v : Flags) : ℤ :=
  let data : Array ℤ := #[2537930855,2541809429,2530811445,2534701132,2542534343,2546405764,2535428119,2539310592,
    3154246614,3159086695,3145362282,3150216233,3159991317,3164822472,3151123443,3155968391,
    2579696939,2584818191,2572429930,2577565906,2583329311,2588443235,2576072752,2581201336,
    3090631885,3096788241,3081896072,3088070129,3094998429,3101145974,3086275179,3092440350]
  data[f.toNat*16+right.toNat*8+v.1.toNat*4+v.2.1.toNat*2+v.2.2.toNat]!

def lowerRoot (f right : Bool) (v : Flags) : ℝ := (rootCode f right v:ℝ)/10^8
def upperRoot (f right : Bool) (v : Flags) : ℝ := lowerRoot f right v+1/10^8

private theorem inner_data (v : Flags) (f right : Bool) :
    let H := corner v
    let B := (innerLength f right)^2
    let l := lowerRoot f right v
    let u := upperRoot f right v
    0<l ∧ 0≤2*u-1 ∧ (2*l-1)^2≤1+4*(B*z H f) ∧ 1+4*(B*z H f)≤(2*u-1)^2 ∧
      1≤H.det/(u*covariance.det) ∧
      (pairing precision H-2+B*colDiag f)/2-l-logLower (H.det/(u*covariance.det))/2<0 := by
  obtain ⟨a,b,c⟩ := v
  cases a <;> cases b <;> cases c <;> cases f <;> cases right <;>
    norm_num [corner,innerLength,lowerRoot,upperRoot,rootCode,logLower,z,covariance,precision,colX,colY,colDiag,
      pairing,form,Sym.det]

theorem cost_upper_from_root {H : Sym} (hh : H.Pos) (f : Bool) {B l u : ℝ} (hB : 0≤B)
    (data : 0<l ∧ 0≤2*u-1 ∧ (2*l-1)^2≤1+4*(B*z H f) ∧ 1+4*(B*z H f)≤(2*u-1)^2 ∧
      1≤H.det/(u*covariance.det) ∧ (pairing precision H-2+B*colDiag f)/2-l-logLower (H.det/(u*covariance.det))/2<0) :
    nominal H f B<1 := by
  let r := Angular.root 1 (√(B*z H f))
  obtain ⟨hl,hu,hs₀,hs₁,hlg,hn⟩ := data
  have hz : 0<z H f := column_energy hh f
  have hcov : 0<covariance.det := by norm_num [covariance,Sym.det]
  have hr : r=(1+√(1+4*(B*z H f)))/2 := by simp [r,Angular.root,sq_sqrt (mul_nonneg hB hz.le)]
  have hlo : l≤r := by have H := Real.le_sqrt_of_sq_le hs₀;rw [hr];linarith only [H]
  have hhi : r≤u := by have H := (Real.sqrt_le_iff).2 ⟨hu,hs₁⟩;rw [hr];linarith only [H]
  have hrpos : 0<r := hl.trans_le hlo
  have hupos : 0<u := hrpos.trans_le hhi
  have hx := (logLower_le hlg).trans (log_le_log (div_pos hh.2 (mul_pos hupos hcov))
    (div_le_div_of_nonneg_left hh.2.le (mul_pos hrpos hcov) (mul_le_mul_of_nonneg_right hhi hcov.le)))
  rw [log_div hh.2.ne' (mul_pos hrpos hcov).ne',log_mul hrpos.ne' hcov.ne'] at hx
  change nominal H f B<1
  rw [nominal,Angular.nominal,(Angular.optimizer zero_lt_one _).2,central,log_div hh.2.ne' hcov.ne']
  change (pairing precision H-2-(log H.det-log covariance.det))/2+B*colDiag f/2-(r-1-1/2*log (r/1))<1
  rw [div_one]
  change (pairing precision H-2+B*colDiag f)/2-l-logLower (H.det/(u*covariance.det))/2<0 at hn
  linarith only [hn,hlo,hx]

theorem strictly_inside (v : Flags) (f right : Bool) : nominal (corner v) f ((innerLength f right)^2)<1 :=
  cost_upper_from_root (corner_pos v) f (sq_nonneg _) (inner_data v f right)

theorem box_inner {H : Sym} (h : Peak.Upper.PeakBox H.mat) (hH : H.Pos) (f : Bool) {B : ℝ}
    (hB : B∈Icc ((innerLength f false)^2) ((innerLength f true)^2)) : nominal H f B<1 :=
  between_corners h hH f hB (fun v side => strictly_inside v f side)

end
end ConfidenceBalls.Contact.Diagnostic
