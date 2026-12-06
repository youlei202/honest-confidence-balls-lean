module

public import ConfidenceBalls.ContactAngularIntegral
public import ConfidenceBalls.ContactWindowPrior

/-! Identification of the spherical likelihood exponent with the
prescribed-length diagnostic cost in arbitrary column geometry. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

theorem rank_angular (a : η) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {v b : ℝ} (hv : 0<v) (hb : 0≤b) (e : ι→ℝ) :
    rankRate η v G e b H=wishartCost v G H+b*Gram.loss G⁻¹ e/2-v*Angular.envelope 1 (√(b*signal G H e)/v) := by
  let p:=G⁻¹*ᵥe
  let z:=Gram.loss H p
  let k:=positiveRoot v b z
  let P:=v • H⁻¹
  let W:=dualPrecision v b k H p
  have hp:=hH.inv.smul hv
  have hz : 0≤z:=Gram.loss_nonneg hH.posSemidef p
  obtain ⟨hk,eqn⟩:=positiveRoot_spec hv hb hz
  change 0<k at hk
  change k^2=v*k+b*z at eqn
  have hi : P⁻¹=v⁻¹ • H:=by
    apply Matrix.inv_eq_right_inv
    simp [P,smul_smul,hv.ne',nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne')]
  have hez : Gram.loss P⁻¹ p=v⁻¹*z:=by rw [hi];simp only [Gram.loss,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,z]
  have hdet : W.det=P.det*(k/v):=by
    change (P+spike (b/k) p).det=_
    rw [det_add_spike hp,hez];congr 1;field_simp;linear_combination -eqn
  have hlog : log W.det=(Fintype.card ι:ℝ)*log v-log H.det+log (k/v):=by
    rw [hdet,log_mul hp.det_pos.ne' (div_pos hk hv).ne']
    rw [det_smul,log_mul (pow_ne_zero _ hv.ne') hH.inv.det_pos.ne',log_pow,det_nonsing_inv,Ring.inverse_eq_inv',log_inv];ring
  have htr : (W*H).trace=v*(Fintype.card ι:ℝ)+(b/k)*z:=by
    dsimp only [W,dualPrecision];rw [add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),trace_add,trace_smul,trace_smul,trace_one]
    rw [trace_mul_comm (vecMulVec p p),mul_vecMulVec,trace_vecMulVec];simp only [smul_eq_mul];rw [dotProduct_comm];rfl
  have hroot : Angular.root 1 (√(b*z)/v)=k/v:=by
    have hh : √(1^2+4*(√(b*z)/v)^2)=√(v^2+4*b*z)/v:=by
      apply (sqrt_eq_iff_eq_sq (by positivity) (div_nonneg (sqrt_nonneg _) hv.le)).mpr
      rw [div_pow,div_pow,sq_sqrt (mul_nonneg hb hz),sq_sqrt (by positivity)];field_simp
    unfold Angular.root;rw [hh];dsimp only [k,positiveRoot];field_simp
  have hr:= (Angular.optimizer zero_lt_one (√(b*z)/v)).2
  rw [hroot,div_one] at hr
  have hc:=rank_expr a hG hH hv hb e
  change rankRate η v G e b H=(dualNormal G W*H).trace+v*(log W.det+log G.det)/2-b*(z/k-Gram.loss G⁻¹ e)/2 at hc
  change rankRate η v G e b H=wishartCost v G H+b*Gram.loss G⁻¹ e/2-v*Angular.envelope 1 (√(b*z)/v)
  rw [hc,hr,dualNormal,Matrix.smul_mul,trace_smul,smul_eq_mul,sub_mul,trace_sub,htr,hlog,wishartCost]
  have hbk : b*(z/k)=k-v:=by field_simp [hk.ne'];linear_combination -eqn
  have hkv : v*(k/v)=k:=mul_div_cancel₀ _ hv.ne'
  linear_combination -hbk+hkv

end
end ConfidenceBalls.Contact
