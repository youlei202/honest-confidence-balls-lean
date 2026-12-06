module

public import ConfidenceBalls.ContactAngularTangent
public import ConfidenceBalls.ContactShellMixture

/-! Quadratic lower comparison of the nominal log likelihood against
a centered Gaussian at the prescribed diagnostic, in all directions
tangent to its supporting hyperplane. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

theorem central_at_gram {v : ℝ} (hv : 0<v) (G : Matrix ι ι ℝ) {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    centralLog v (v⁻¹•H) G H= -wishartCost v G H := by
  let Q:=v⁻¹•H
  have invQ : Q⁻¹=v • H⁻¹:=by
    apply Matrix.inv_eq_right_inv
    simp [Q,smul_smul,hv.ne',mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne')]
  change centralLog v Q G H=_
  rw [centralLog,invQ,sub_mul,trace_sub,Matrix.smul_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
    trace_smul,smul_eq_mul,trace_one,wishartCost]
  simp only [Q,det_smul,log_mul (pow_ne_zero _ (inv_ne_zero hv.ne')) hH.det_pos.ne',log_pow,log_inv]
  ring

theorem signal_sub (G H X : Matrix ι ι ℝ) (e : ι→ℝ) :
    signal G X e-signal G H e=signal G (X-H) e:=by simp only [signal,Gram.loss,Matrix.sub_mulVec,dotProduct_sub]

theorem shell_log_lower (a : η) {v b : ℝ} (hv : 0<v) (hb : 0≤b) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    (e : ι→ℝ) (hz : 0<signal G H e) {X : Matrix ι ι ℝ} (hx : 0≤signal G X e) :
    let k:=rankRoot v b G H e
    let A:=normalAt v b k G H e
    let z:=signal G H e
    (-rankRate η v G e b H)-(A*(X-H)).trace-b/(2*k*z)*(signal G X e-z)^2≤
      centralLog v (v⁻¹ • H) G X-b*Gram.loss G⁻¹ e/2+sphericalGain v b (signal G X e) := by
  let Q:=v⁻¹•H
  let p:=G⁻¹*ᵥe
  let z:=signal G H e
  let k:=rankRoot v b G H e
  let A:=normalAt v b k G H e
  have invQ : Q⁻¹=v • H⁻¹:=by
    apply Matrix.inv_eq_right_inv
    simp [Q,smul_smul,hv.ne',mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne')]
  have outer (T : Matrix ι ι ℝ) : (vecMulVec p p*T).trace=signal G T e:=by
    rw [trace_mul_comm,mul_vecMulVec,trace_vecMulVec];exact dotProduct_comm ..
  have hd : centralLog v Q G X-centralLog v Q G H+(b/(2*k))*(signal G X e-z) = -(A*(X-H)).trace:=by
    let B:=G⁻¹-v • H⁻¹
    have hA : A=(1/2:ℝ)•(B-(b/k)•vecMulVec p p):=by unfold A normalAt dualNormal dualPrecision B p;congr 1;abel
    have htrace : (A*(X-H)).trace=(1/2)*((B*X).trace-(B*H).trace-(b/k)*(signal G X e-z)):=by
      rw [hA,Matrix.smul_mul,trace_smul,smul_eq_mul,Matrix.sub_mul,trace_sub,Matrix.smul_mul,trace_smul,smul_eq_mul,outer,←signal_sub,Matrix.mul_sub,trace_sub]
    rw [htrace,centralLog,centralLog,invQ];change (v*(_-_)-(B*X).trace)/2-(v*(_-_)-(B*H).trace)/2+_= -(_*_)
    ring
  have hc:=central_at_gram hv G hH
  change centralLog v Q G H= -wishartCost v G H at hc
  have ht:=spherical_tangent hv hb hz hx
  change sphericalGain v b z+b/(2*k)*(signal G X e-z)-b/(2*k*z)*(signal G X e-z)^2≤sphericalGain v b (signal G X e) at ht
  have hr:=rank_angular a hG hH hv hb e
  change rankRate η v G e b H=wishartCost v G H+b*Gram.loss G⁻¹ e/2-sphericalGain v b z at hr
  change -rankRate η v G e b H-(A*(X-H)).trace-_≤centralLog v Q G X- _+_
  linarith only [hd,hc,ht,hr]

end
end ConfidenceBalls.Contact
