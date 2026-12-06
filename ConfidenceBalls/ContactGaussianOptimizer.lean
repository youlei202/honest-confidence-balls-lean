module

public import ConfidenceBalls.ContactGaussianEquality

/-! The covariance optimizer in the rank-one diagnostic problem follows from
a scalar quadratic equation. It realizes every positive definite diagnostic,
including shifts outside any eigenspace of the design. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

def dualPrecision (τ b k : ℝ) (H : Matrix ι ι ℝ) (p : ι→ℝ) :=
  τ • H⁻¹+(b/k) • vecMulVec p p

def dualNormal (G W : Matrix ι ι ℝ) := (1/2:ℝ) • (G⁻¹-W)

theorem dual_precision_pos {τ b k : ℝ} (hτ : 0<τ) (hb : 0≤b) (hk : 0<k)
    {H : Matrix ι ι ℝ} (hH : H.PosDef) (p : ι→ℝ) : (dualPrecision τ b k H p).PosDef := by
  have hp : (vecMulVec p p).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star p
  exact (hH.inv.smul hτ).add_posSemidef (hp.smul (div_nonneg hb hk.le))

theorem dualNormal_domain (G W : Matrix ι ι ℝ) : G⁻¹-(2*(1:ℝ)) • dualNormal G W=W := by
  unfold dualNormal;module

theorem dualNormal_symm {G W : Matrix ι ι ℝ} (hG : G.PosDef) (hW : W.PosDef) : (dualNormal G W).IsSymm :=
  (hG.inv.isHermitian.isSymm.sub hW.isHermitian.isSymm).smul _

omit [DecidableEq ι] in
private theorem outer_mulvec (x y : ι→ℝ) : vecMulVec x x *ᵥ y=(x ⬝ᵥ y) • x := by
  rw [vecMulVec_mulVec];funext i;exact mul_comm _ _

theorem diagnostic_solution {τ b k : ℝ} (hτ : 0<τ) (hb : 0≤b) (hk : 0<k)
    {H : Matrix ι ι ℝ} (hH : H.PosDef) (p : ι→ℝ)
    (heq : k^2=τ*k+b*Gram.loss H p) :
    let W:=dualPrecision τ b k H p
    let T:=W⁻¹
    let q:=T *ᵥ p
    H=tiltedDiagnostic τ b T q ∧ H *ᵥ p=k • q ∧ q ⬝ᵥ p=Gram.loss H p/k := by
  let W:=dualPrecision τ b k H p
  let T:=W⁻¹
  let q:=T *ᵥ p
  have hW : W.PosDef:=dual_precision_pos hτ hb hk hH p
  have wei : τ+(b/k)*Gram.loss H p=k := by field_simp;linarith
  have hwp : W*ᵥ(H*ᵥp)=k • p := by
    change (τ • H⁻¹+(b/k) • vecMulVec p p)*ᵥ (H*ᵥp)=_
    rw [add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),one_mulVec,outer_mulvec,
      smul_smul,← add_smul]
    exact congrArg (fun z : ℝ=>z • p) wei
  have hTw : T*W=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hW.det_pos.ne')
  have hpq:=congrArg (fun x : ι→ℝ=>T*ᵥx) hwp
  change T*ᵥ(W*ᵥ(H*ᵥp))=T*ᵥ(k • p) at hpq
  rw [mulVec_mulVec,hTw,one_mulVec,mulVec_smul] at hpq
  change H*ᵥp=k • q at hpq
  have hright : p ᵥ* H=k • q := by rw [← mulVec_transpose,hH.isHermitian.isSymm.eq,hpq]
  have hcov : H=tiltedDiagnostic τ b T q := by
    have hh:=congrArg (fun Z : Matrix ι ι ℝ=>Z*H) hTw
    change T*(τ • H⁻¹+(b/k) • vecMulVec p p)*H=1*H at hh
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),mul_one,one_mul,
      mul_vecMulVec,vecMulVec_mul,hright,vecMulVec_smul,smul_smul,div_mul_cancel₀ _ hk.ne'] at hh
    change H=b • vecMulVec q q+τ • T
    rw [add_comm];exact hh.symm
  have hd:=congrArg (fun z : ι→ℝ=>p ⬝ᵥ z) hpq
  change Gram.loss H p=p ⬝ᵥ k • q at hd
  rw [dotProduct_smul,smul_eq_mul,dotProduct_comm p q] at hd
  exact ⟨hcov,hpq,(eq_div_iff hk.ne').mpr (by linarith)⟩

def positiveRoot (τ b t : ℝ) := (τ+√(τ^2+4*b*t))/2

theorem positiveRoot_spec {τ b t : ℝ} (hτ : 0<τ) (hb : 0≤b) (ht : 0≤t) :
    0<positiveRoot τ b t ∧ (positiveRoot τ b t)^2=τ*positiveRoot τ b t+b*t := by
  unfold positiveRoot
  constructor
  · positivity
  · nlinarith only [sq_sqrt (show 0≤τ^2+4*b*t by positivity)]

/-- The selected normal and shifted covariance realize the primal diagnostic
cost and give its global affine support in both the diagnostic and the
squared bias. -/
theorem rank_support_at (a : η) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {τ b k : ℝ} (hτ : 0<τ) (hb : 0≤b) (hk : 0<k) (e : ι→ℝ)
    (heq : k^2=τ*k+b*Gram.loss H (G⁻¹*ᵥe)) :
    let p:=G⁻¹*ᵥe
    let W:=dualPrecision τ b k H p
    let A:=dualNormal G W
    let T:=W⁻¹
    rankRate η τ G e b H=(A*H).trace-(τ*centralCoeff G T+b*biasCoeff G T e) ∧
    biasCoeff G T e=(Gram.loss H p/k-Gram.loss G⁻¹ e)/2 ∧
    ∀ H' : Matrix ι ι ℝ, H'.PosDef → ∀ b'≥0,
      (A*H').trace-(τ*centralCoeff G T+b'*biasCoeff G T e)≤rankRate η τ G e b' H' := by
  let p:=G⁻¹*ᵥe
  let W:=dualPrecision τ b k H p
  let A:=dualNormal G W
  let T:=W⁻¹
  have hW : W.PosDef := dual_precision_pos hτ hb hk hH p
  have he : G⁻¹-(2*(1:ℝ)) • A=W := dualNormal_domain G W
  have hP : (G⁻¹-(2*(1:ℝ)) • A).PosDef := he.symm ▸ hW
  have hT : tiltedCov G A 1=T := congrArg (fun Z : Matrix ι ι ℝ=>Z⁻¹) he
  let q:=tiltedMean G T e
  have ⟨hc,_,hq⟩:=diagnostic_solution hτ hb hk hH p heq
  change H=tiltedDiagnostic τ b T q at hc
  change q ⬝ᵥ p=Gram.loss H p/k at hq
  have lower (H' : Matrix ι ι ℝ) (hH' : H'.PosDef) (b' : ℝ) (hb' : 0≤b') :
      (A*H').trace-(τ*centralCoeff G T+b'*biasCoeff G T e)≤rankRate η τ G e b' H' := by
    have hh:=cumulant_support_lower a hG hP hτ hb' e hH'
    simpa only [hT,one_mul] using hh
  have hs:=attained_cumulant hG hP τ b e
  dsimp only at hs
  rw [hT,one_mul] at hs
  change (A*tiltedDiagnostic τ b T q).trace-(τ*divergence G T+b*Gram.loss G⁻¹ (q-e)/2)=_ at hs
  rw [← hc] at hs
  have hu:=(tiltedDiagnostic_cost a hτ hb hG hW.inv e q).1
  change rankRate η τ G e b (tiltedDiagnostic τ b T q)≤_ at hu
  rw [← hc] at hu
  refine ⟨le_antisymm (by linarith only [hu,hs]) (lower H hH b hb),?_,lower⟩
  have hm:=solve_tiltedMean (T := T) hW.inv G e
  change T⁻¹*ᵥq=p at hm
  change (q ⬝ᵥ T⁻¹ *ᵥ q-Gram.loss G⁻¹ e)/2=_
  rw [hm,hq]

end
end ConfidenceBalls.Contact
