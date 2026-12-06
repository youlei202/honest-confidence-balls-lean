module

public import ConfidenceBalls.GaussianFaceContrasts

/-! Strict face costs in units of one row. Blending every closed feasible
Gram with the true covariance gives a common strict diagnostic and costs
below the nominal exponent. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped MatrixOrder

noncomputable section

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq ι] [DecidableEq κ]

def strictFace (f : κ→ι) (G : Matrix ι ι ℝ) (a : ℝ) (S : Matrix ι ι ℝ) : Prop :=
  ∃ T : Matrix ι ι ℝ, T.PosDef ∧ (S-T).PosSemidef ∧
    divergence G T+((G.submatrix f f)⁻¹*(S-T).submatrix f f).trace/2<a

theorem nominal_factor {G S : Matrix ι ι ℝ} (hG : G.PosDef) (f : κ→ι) (hf : Function.Injective f)
    {a : ℝ} (h : strictFace f G a S) :
    ∃ (T Y M : Matrix ι ι ℝ), T.PosDef ∧ Yᵀ*Y+T=S ∧
      divergence G T+factorTrace G (Y-M) 1/2<a ∧ M*(selectRows f)ᵀ=0 := by
  obtain ⟨T,ht,hs,hc⟩:=h
  let A:=selectRows f
  let Y:=CFC.sqrt (S-T)
  let Q:=Y*Aᵀ
  let M:=Y-faceCorrection G A Q
  have hA : (A*G*Aᵀ).PosDef := by rw [show A=selectRows f from rfl,select_block];exact hG.submatrix hf
  have hY : Yᵀ*Y=S-T := by
    rw [show Yᵀ=Y from (CFC.sqrt_nonneg (S-T)).isSelfAdjoint.isHermitian.isSymm.eq]
    exact CFC.sqrt_mul_sqrt_self _ hs.nonneg
  have hQ : Qᵀ*Q=(S-T).submatrix f f := by
    change (Y*Aᵀ)ᵀ*(Y*Aᵀ)=_
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc Yᵀ,hY,← Matrix.mul_assoc]
    exact select_block f _
  refine ⟨T,Y,M,ht,by rw [hY,sub_add_cancel],?_,?_⟩
  · rw [show Y-M=faceCorrection G A Q by dsimp [M];abel,faceCorrection_cost hG A hA Q,hQ]
    simpa only [A,select_block] using hc
  · dsimp only [M]
    rw [Matrix.sub_mul,faceCorrection_contrast G A hA Q]
    exact sub_self _

/-- The factor t is in inverse row units, so the limiting map as the
strictness margin vanishes is S ↦ S/τ. -/
def blend (G S : Matrix ι ι ℝ) (τ t : ℝ) := t•S+(1-t*τ)•G

theorem strict_blend {G S : Matrix ι ι ℝ} (hG : G.PosDef) (f : κ→ι)
    {τ t a : ℝ} (hτ : 0<τ) (ht : 0<t) (htτ : t*τ≤1) (hta : t<a)
    (h : jointAccept f G τ 1 S) : strictFace f G a (blend G S τ t) := by
  obtain ⟨T,ht0,hst,hc⟩:=h
  have hv : (blend G T τ t).PosDef := (ht0.smul ht).add_posSemidef (hG.posSemidef.smul (sub_nonneg.mpr htτ))
  have hs : blend G S τ t-blend G T τ t=t•(S-T) := by simp [blend,smul_sub]
  have hscale : wishartCost 1 G (blend G T τ t)=divergence G (blend G T τ t) := by
    simpa only [one_smul,one_mul] using cost_scale (G := G) hv (a := 1) zero_lt_one
  have hrate := cost_transfer hG ht0 hτ zero_lt_one ht htτ
  change wishartCost 1 G (blend G T τ t) ≤ _ at hrate
  rw [hscale] at hrate
  refine ⟨_,hv,hs ▸ hst.smul ht.le,?_⟩
  rw [hs,show (t•(S-T)).submatrix f f=t•(S-T).submatrix f f from rfl,
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hc ht.le]

end
end ConfidenceBalls.MultiFace
