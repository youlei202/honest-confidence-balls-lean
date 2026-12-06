module

public import ConfidenceBalls.ContactWindowBoxes
public import ConfidenceBalls.ContactShellTangent

/-! The nominal cost and its supporting normal at a moving minimizer.
The exact rescaling holds at positive testing levels. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

theorem signal_smul (v : ℝ) (G H : DiagnosticMatrix) (e : Fin 2→ℝ) :
    signal G (v•H) e=v*signal G H e:=by simp only [signal,Gram.loss,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem rank_root_scale {s : ℝ} (hs : 0<s) (v b : ℝ) (G H : DiagnosticMatrix) (e : Fin 2→ℝ) :
    rankRoot (s*v) (s*b) G (s•H) e = s*rankRoot v b G H e:=by
  simp only [rankRoot,positiveRoot,signal_smul]
  rw [show (s*v)^2+4*(s*b)*(s*signal G H e)=s^2*(v^2+4*b*signal G H e) by ring,
      sqrt_mul (sq_nonneg _),sqrt_sq hs.le];ring

theorem normal_scale {s v b k : ℝ} (hs : 0<s) (G : DiagnosticMatrix) {H : DiagnosticMatrix} (hH : H.PosDef)
    (e : Fin 2→ℝ) :
    normalAt (s*v) (s*b) (s*k) G (s•H) e=normalAt v b k G H e := by
  have invH : (s•H)⁻¹=s⁻¹ • H⁻¹:=by
    apply Matrix.inv_eq_right_inv
    simp [smul_smul,hs.ne',mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne')]
  unfold normalAt dualPrecision;rw [invH,smul_smul,mul_div_mul_left _ _ hs.ne',show (s*v)*s⁻¹=v by field_simp]

theorem window_nominal_rate {D : DiagnosticMatrix} (hD : D.PosDef) {v b : ℝ} (hv : 0<v) (hb : 0≤b)
    (i j : Fin 2) (hij : i≠j) (hr : 0<testingExponent v D i j b) :
    let r:=testingExponent v D i j b
    let H:=windowGram v r D i j
    let e:=registry i
    H.PosDef ∧ 0<signal D H e ∧ rankRate (Fin 2) v D e b H=r ∧
        normalAt v b (rankRoot v b D H e) D H e=nominalMatrix (v/r) D i j := by
  let r:=testingExponent v D i j b
  let s:=v/r
  let T:=point s D i j
  let B:=squaredContact s D i j
  let e:=registry i
  have hs : 0<s:=div_pos hv hr
  have ht:=point_spec hD hs i j hij
  have hT : T.PosDef:=ht.1
  have hB : 0≤B:=(paper_contact_geometry hD hs i j hij).1.le
  have eqb : b=r*B:=bias_at_testing hv hb hD i j hij hr
  have eqv : r*s=v:=mul_div_cancel₀ _ hr.ne'
  have Hpd:=(hT.smul hr)
  have he : e≠0:=by intro he;have hh:=congrFun he i;simp [e,registry] at hh
  have hp : D⁻¹ *ᵥ e≠0:=by intro h;have hh:=Gram.solve hD e;rw [h,mulVec_zero] at hh;exact he hh.symm
  have rate : rankRate (Fin 2) s D e B T=1:=((paper_contact_geometry hD hs i j hij).2.2.1 T hT ht.2.2.1 ht.2.2.2).1
  change (r•T).PosDef ∧ 0<signal D (r•T) e ∧ rankRate (Fin 2) v D e b (r•T)=r ∧
      normalAt v b (rankRoot v b D (r•T) e) D (r•T) e=nominalMatrix s D i j
  refine ⟨Hpd,Gram.loss_pos Hpd hp,?_,?_⟩
  · rw [eqb,←eqv,rank_scale (0:Fin 2) hD hT hs hB hr,rate,mul_one]
  · rw [eqb,←eqv,rank_root_scale hr,normal_scale hr D hT]
    rfl

end
end ConfidenceBalls.Contact
