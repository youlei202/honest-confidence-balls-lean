module

public import ConfidenceBalls.GaussianLabelUpper
public import ConfidenceBalls.MultiGaussianFaceDiscard

/-! Conditional Gaussian extension of a diagnostic covariance. Retaining
the conditional residual at its true covariance preserves the diagnostic
rate, as follows from data processing in both directions. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem block_pd {G : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hG : G.PosDef) (hD : D.PosDef) :
    (fromBlocks G (0:Matrix ι κ ℝ) 0 D).PosDef := by
  apply (TraceCovariance.diag_psd hG.posSemidef hD.posSemidef).posDef_iff_det_ne_zero.mpr
  rw [det_fromBlocks_zero₂₁]
  exact mul_ne_zero hG.det_pos.ne' hD.det_pos.ne'

theorem block_cost {G W : Matrix ι ι ℝ} {D T : Matrix κ κ ℝ}
    (hG : G.PosDef) (hW : W.PosDef) (hD : D.PosDef) (hT : T.PosDef) (τ : ℝ) :
    wishartCost τ (fromBlocks G (0:Matrix ι κ ℝ) 0 D) (fromBlocks W (0:Matrix ι κ ℝ) 0 T)=
      wishartCost τ G W+wishartCost τ D T := by
  have inv : (fromBlocks G (0:Matrix ι κ ℝ) 0 D)⁻¹=fromBlocks G⁻¹ 0 0 D⁻¹ := by
    have gh : IsUnit G:= (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
    have dh : IsUnit D:= (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hD.det_pos.ne')
    simp [inv_fromBlocks_zero₂₁_of_isUnit_iff G (0:Matrix ι κ ℝ) D (iff_of_true gh dh)]
  have tr (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) : (fromBlocks A (0:Matrix ι κ ℝ) 0 B).trace=A.trace+B.trace := by
    unfold Matrix.trace;rw [Fintype.sum_sum_type];rfl
  unfold wishartCost
  rw [inv,fromBlocks_multiply,det_fromBlocks_zero₂₁,det_fromBlocks_zero₂₁,log_mul hW.det_pos.ne' hT.det_pos.ne',
    log_mul hG.det_pos.ne' hD.det_pos.ne',Fintype.card_sum,Nat.cast_add]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,tr]
  ring

def extendWeight (G : Matrix ι ι ℝ) (P : Matrix κ ι ℝ) := G*Pᵀ*(P*G*Pᵀ)⁻¹

def extendNoise (G : Matrix ι ι ℝ) (P : Matrix κ ι ℝ) := (1:Matrix ι ι ℝ)-extendWeight G P*P

omit [DecidableEq ι] in
theorem extended_identity {G : Matrix ι ι ℝ} (P : Matrix κ ι ℝ) (hD : (P*G*Pᵀ).PosDef) :
    P*extendWeight G P=1 := by
  rw [extendWeight,← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD.det_pos.ne')

theorem extended_nominal {G : Matrix ι ι ℝ} (hG : G.PosDef) (P : Matrix κ ι ℝ) (hD : (P*G*Pᵀ).PosDef) :
    let E:=extendNoise G P
    let R:=extendWeight G P
    E*G*Eᵀ+R*(P*G*Pᵀ)*Rᵀ=G := by
  let D:=P*G*Pᵀ
  let R:=extendWeight G P
  let E:=extendNoise G P
  have hr : R*D=G*Pᵀ := Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hD.det_pos.ne')
  have ht : D*Rᵀ=P*G := by
    have hsym : Dᵀ=D:=hD.isHermitian.isSymm.eq
    simpa only [transpose_mul,transpose_transpose,hsym,hG.isHermitian.isSymm.eq] using congrArg Matrix.transpose hr
  have dg : E*G=G-R*(P*G) := by change (1-R*P)*G=_;rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  have dz : E*G*Pᵀ=0 := by rw [dg,Matrix.sub_mul,Matrix.mul_assoc,hr,sub_self]
  have dd : E*G*Eᵀ=E*G := by
    change E*G*(1-R*P)ᵀ=_
    rw [transpose_sub,transpose_one,transpose_mul,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,dz,Matrix.zero_mul,sub_zero]
  change E*G*Eᵀ+R*D*Rᵀ=G
  rw [dd,dg,Matrix.mul_assoc,ht];abel

theorem extended_mahalanobis {G : Matrix ι ι ℝ} (hG : G.PosDef) (P : Matrix κ ι ℝ) (hD : (P*G*Pᵀ).PosDef)
    (x : κ→ℝ) : Gram.loss G⁻¹ (extendWeight G P*ᵥx)=Gram.loss (P*G*Pᵀ)⁻¹ x := by
  let D:=P*G*Pᵀ
  let R:=extendWeight G P
  have hi : G⁻¹*R=Pᵀ*D⁻¹ := by
    change G⁻¹*(G*Pᵀ*D⁻¹)=_
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),Matrix.one_mul]
  have hR : Rᵀ*Pᵀ=1 := by rw [← transpose_mul,show P*R=1 from extended_identity P hD,transpose_one]
  rw [loss_factor]
  change Gram.loss (Rᵀ*G⁻¹*R) x=_
  rw [Matrix.mul_assoc,hi,← Matrix.mul_assoc,hR,Matrix.one_mul]

def centralExtension (G : Matrix ι ι ℝ) (P : Matrix κ ι ℝ) (τ : ℝ) (T : Matrix κ κ ℝ) :=
  let E:=extendNoise G P
  let R:=extendWeight G P
  τ • (E*G*Eᵀ)+R*T*Rᵀ

theorem extend_covariance_explicit {G : Matrix ι ι ℝ} (hG : G.PosDef) (P : Matrix κ ι ℝ)
    (hD : (P*G*Pᵀ).PosDef) {T : Matrix κ κ ℝ} (hT : T.PosDef) {τ : ℝ} (hτ : 0<τ) :
    let U:=centralExtension G P τ T
    U.PosDef ∧ P*U*Pᵀ=T ∧ wishartCost τ G U≤wishartCost τ (P*G*Pᵀ) T := by
  let D:=P*G*Pᵀ
  let R:=extendWeight G P
  let E:=extendNoise G P
  let A:=fromCols E R
  let V:=fromBlocks (τ•G) (0:Matrix ι κ ℝ) 0 T
  let S:=fromBlocks G (0:Matrix ι κ ℝ) 0 D
  have hE : E+R*P=1:=sub_add_cancel ..
  have hi : Function.Injective A.vecMul := by
    have hr : A*fromRows (1:Matrix ι ι ℝ) P=1 := by simpa only [A,fromCols_mul_fromRows,Matrix.mul_one] using hE
    intro x y he
    have hh:=congrArg (fun z=>z ᵥ* fromRows (1:Matrix ι ι ℝ) P) he
    simpa only [vecMul_vecMul,hr,vecMul_one] using hh
  have eqG : A*S*Aᵀ=G := by
    simpa only [A,S,fromCols_mul_fromBlocks,transpose_fromCols,fromCols_mul_fromRows,Matrix.mul_zero,zero_add,add_zero]
      using extended_nominal hG P hD
  have hr : P*R=1:=extended_identity P hD
  have hp : P*E=0:=by change P*(1-R*P)=_;rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hr,Matrix.one_mul,sub_self]
  have hproj : P*A=fromCols (0:Matrix κ ι ℝ) (1:Matrix κ κ ℝ) := by change P*fromCols E R=_;rw [mul_fromCols,hp,hr]
  have hpV : V.PosDef:=block_pd (hG.smul hτ) hT
  have hU : centralExtension G P τ T=A*V*Aᵀ := by
    simp [centralExtension,A,V,E,R,fromCols_mul_fromBlocks,transpose_fromCols,fromCols_mul_fromRows]
  dsimp only
  rw [hU]
  refine ⟨congruence_posDef hpV hi,?_,?_⟩
  · have eq : P*(A*V*Aᵀ)*Pᵀ=(P*A)*V*(P*A)ᵀ := by simp only [Matrix.mul_assoc,transpose_mul]
    rw [eq,hproj]
    simp [V,fromCols_mul_fromBlocks,transpose_fromCols,fromCols_mul_fromRows]
  · have hh:=cost_contrast (block_pd hG hD) hpV A hi hτ
    change wishartCost τ (A*S*Aᵀ) (A*V*Aᵀ)≤wishartCost τ S V at hh
    rw [eqG] at hh
    have he : wishartCost τ S V=wishartCost τ D T := by
      rw [show wishartCost τ S V=wishartCost τ G (τ•G)+wishartCost τ D T from block_cost hG (hG.smul hτ) hD hT τ,
        cost_scale hG hτ,divergence_self hG,mul_zero,zero_add]
    exact hh.trans_eq he

theorem extend_covariance {G : Matrix ι ι ℝ} (hG : G.PosDef) (P : Matrix κ ι ℝ)
    (hD : (P*G*Pᵀ).PosDef) {T : Matrix κ κ ℝ} (hT : T.PosDef) {τ : ℝ} (hτ : 0<τ) :
    ∃ U : Matrix ι ι ℝ,U.PosDef ∧ P*U*Pᵀ=T ∧ wishartCost τ G U≤wishartCost τ (P*G*Pᵀ) T :=
  ⟨_,extend_covariance_explicit hG P hD hT hτ⟩

end
end ConfidenceBalls.MultiFace
