module

public import ConfidenceBalls.ContactAngularRate

/-! Quadratic remainder for the lower tangent to the exact spherical
log likelihood. Only the signal in the prescribed direction enters
the error term. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

def sphericalGain (v b z : ℝ):=v*Angular.envelope 1 (√(b*z)/v)

private theorem tangent_sqrt {z x : ℝ} (hz : 0<z) (hx : 0≤x) :
    (x-z)-(x-z)^2/z≤2*√z*(√x-√z) := by
  let a:=√x
  let c:=√z
  have hc : 0<c:=sqrt_pos.mpr hz
  have ha : 0≤a:=sqrt_nonneg _
  have he : x-z=(a-c)*(a+c):=by nlinarith only [sq_sqrt hx,sq_sqrt hz.le]
  have h : z≤(a+c)^2:=by nlinarith only [sq_sqrt hz.le,sq_nonneg a,mul_nonneg ha hc.le]
  have hdiff : (a-c)^2≤(x-z)^2/z:=(le_div_iff₀ hz).mpr (by rw [he,mul_pow];gcongr)
  nlinarith only [hdiff,sq_sqrt hx,sq_sqrt hz.le]

theorem spherical_tangent {v b z x : ℝ} (hv : 0<v) (hb : 0≤b) (hz : 0<z) (hx : 0≤x) :
    let k:=positiveRoot v b z
    sphericalGain v b x≥sphericalGain v b z+(b/(2*k))*(x-z)-(b/(2*k*z))*(x-z)^2 := by
  let k:=positiveRoot v b z
  let t:=√(b*z)/v
  let s:=√(b*x)/v
  let m:=cosineAt t
  have ht : 0≤t:=div_nonneg (sqrt_nonneg _) hv.le
  have hs : 0≤s:=div_nonneg (sqrt_nonneg _) hv.le
  obtain ⟨hm,hm',_,_,he⟩:=cosine_stationary ht
  change 0≤m at hm
  change m<1 at hm'
  have hg:=cosine_stationary hs
  have hmax:=(Angular.greatest_at_stationary (v:=1) zero_lt_one (Angular.optimizer zero_lt_one s).1 (by simpa only [one_mul,cosineAt] using hg.2.2.2.1)).2
    (show Angular.reward 1 s m∈Angular.reward 1 s '' Ioo (-1) 1 from ⟨m,⟨by linarith,hm'⟩,rfl⟩)
  change Angular.reward 1 s m≤Angular.reward 1 s (cosineAt s) at hmax
  rw [←hg.2.2.2.2] at hmax
  have hlow : v*Angular.envelope 1 t+v*(s-t)*m≤v*Angular.envelope 1 s:=by
    rw [he];change v*Angular.reward 1 t m+_≤_
    have hmul:=mul_le_mul_of_nonneg_left hmax hv.le
    unfold Angular.reward at hmul ⊢
    linarith only [hmul]
  have hk:=(positiveRoot_spec hv hb hz.le).1
  change 0<k at hk
  have hroot : Angular.root 1 t=k/v:=by
    have hh : √(1^2+4*(√(b*z)/v)^2)=√(v^2+4*b*z)/v:=by
      apply (sqrt_eq_iff_eq_sq (by positivity) (div_nonneg (sqrt_nonneg _) hv.le)).mpr
      rw [div_pow,div_pow,sq_sqrt (mul_nonneg hb hz.le),sq_sqrt (by positivity)];field_simp
    unfold Angular.root t;rw [hh];dsimp only [k,positiveRoot];field_simp
  have hm'':m=√b*√z/k:=by dsimp only [m,cosineAt];rw [hroot];dsimp only [t];rw [sqrt_mul hb];field_simp
  have hid : v*(s-t)*m=b/k*√z*(√x-√z):=by
    have he' : v*(s-t)=√b*(√x-√z):=by dsimp only [s,t];rw [sqrt_mul hb,sqrt_mul hb];field_simp
    rw [he',hm'']
    calc
      _=(√b)^2/k*√z*(√x-√z):=by ring
      _=_:=by rw [sq_sqrt hb]
  have hbound:=mul_le_mul_of_nonneg_left (tangent_sqrt hz hx) (div_nonneg hb (show 0≤2*k by positivity))
  change sphericalGain v b z+(b/(2*k))*(x-z)-(b/(2*k*z))*(x-z)^2≤sphericalGain v b x
  change v*Angular.envelope 1 t+_ -_≤v*Angular.envelope 1 s
  rw [hid] at hlow
  apply le_trans _ hlow
  have h1 : b/(2*k*z)*(x-z)^2=b/(2*k)*((x-z)^2/z):=by ring
  have h2 : b/k*√z*(√x-√z)=(b/(2*k))*(2*√z*(√x-√z)):=by ring
  rw [h1,h2];linarith only [hbound]

end
end ConfidenceBalls.Contact
