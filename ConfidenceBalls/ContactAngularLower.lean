module

public import ConfidenceBalls.Angular
public import ConfidenceBalls.ContactGaussianGamma

/-! A uniform lower estimate near the saddle of the spherical Gaussian
likelihood. The displacement parallel to the observed direction and its
orthogonal squared norm are controlled on their ordinary Gaussian
fluctuation scales. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

def cosineAt (x : ℝ):=x/Angular.root 1 x

theorem cosine_stationary {x : ℝ} (hx : 0≤x) :
    0≤cosineAt x ∧ cosineAt x<1 ∧ 0<1-(cosineAt x)^2 ∧ x*(1-(cosineAt x)^2)=cosineAt x ∧
    Angular.envelope 1 x=Angular.reward 1 x (cosineAt x) := by
  let k:=Angular.root 1 x
  have hk : 0<k:=by dsimp only [k,Angular.root];positivity
  have eqn : k^2=k+x^2:=by
    have hh:=sq_sqrt (show (0:ℝ)≤1^2+4*x^2 by positivity)
    dsimp [k,Angular.root];norm_num at hh ⊢;linear_combination hh/4
  have hid : 1-(cosineAt x)^2=1/k:=by change 1-(x/k)^2=1/k;field_simp [hk.ne'];linarith only [eqn]
  have ht:=(Angular.optimizer zero_lt_one x).1
  have st : x*(1-(cosineAt x)^2)=cosineAt x:=by rw [hid];change x*(1/k)=x/k;ring
  exact ⟨div_nonneg hx hk.le,ht.2,hid ▸ one_div_pos.mpr hk,st,(Angular.greatest_at_stationary zero_lt_one ht (by simpa only [one_mul] using (show x*(1-(x/Angular.root 1 x)^2)=x/Angular.root 1 x from st))).csSup_eq⟩

private theorem inv_sqrt_tangent {w : ℝ} (hw : 0<w) : (3-w)/2≤1/√w := by
  apply (le_div_iff₀ (sqrt_pos.mpr hw)).mpr
  have h:=mul_nonneg (sq_nonneg (√w-1)) (show 0≤√w+2 by positivity)
  have he:=sq_sqrt hw.le
  nlinarith only [h,he,congrArg (fun x : ℝ=>x*√w) he]

theorem angular_local_lower {t m x y h D : ℝ} (ht : 0≤t) (hm : 0≤m) (hm' : m<1)
    (hs : t*(1-m^2)=m) (hh : 0≤h) (hh' : h≤1) (hD : 0≤D) (hx : x-m∈Icc 0 h)
    (hy : |y-(1-m^2)|≤D*h) (hw : 0<x^2+y) :
    t*m-t*(4+D)*h^2/2≤t*x/√(x^2+y)-m*x+m^2/2+t*m*y/2 := by
  let u:=x-m
  let v:=y-(1-m^2)
  have hu : 0≤u:=hx.1
  have hu' : u≤h:=hx.2
  have hv : v≤D*h:=(abs_le.mp hy).2
  have hx' : 0≤x:=by linarith only [hm,hx.1]
  have h₁:=mul_le_mul_of_nonneg_left (inv_sqrt_tangent hw) (mul_nonneg ht hx')
  have approx : t*x/√(x^2+y)≥t*x*(3-(x^2+y))/2:=by convert h₁ using 1 <;> ring
  have h₂ : 3*m*u+u^2+v≤(4+D)*h:=by
    have hmu:=mul_le_mul_of_nonneg_right hm'.le hu
    have hus:=mul_le_mul_of_nonneg_left (hu'.trans hh') hu
    nlinarith only [hmu,hus,hu',hv]
  have h₃ : u*(3*m*u+u^2+v)≤(4+D)*h^2:=by
    have h₄:=mul_le_mul_of_nonneg_left h₂ hu
    have h₅:=mul_le_mul_of_nonneg_right hu' (mul_nonneg (by linarith : 0≤4+D) hh)
    nlinarith only [h₄,h₅]
  have eqn : t*x*(3-(x^2+y))/2-m*x+m^2/2+t*m*y/2 = t*m-t*u*(3*m*u+u^2+v)/2:=by
    dsimp only [u,v];linear_combination (x-m/2)*hs
  have hbudget:=mul_le_mul_of_nonneg_left h₃ ht
  linarith only [approx,eqn,hbudget]

end
end ConfidenceBalls.Contact
