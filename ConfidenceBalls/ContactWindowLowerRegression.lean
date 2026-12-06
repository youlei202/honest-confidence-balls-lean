module

public import ConfidenceBalls.ContactWindowLowerUnique
public import ConfidenceBalls.GaussianSchurBlocks
public import ConfidenceBalls.GaussianFaceContrasts

/-! Keeping the conditional Gaussian regression fixed preserves the exact
diagnostic divergence. The constrained minimizer is unique even at the
zero-variance boundary of a one-column Gaussian prior. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MultiGaussian MultiFace TraceGaussian LabelReflection
open scoped Matrix Topology

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def regressionShear (W : Matrix ι κ ℝ) : Matrix (ι⊕κ) (ι⊕κ) ℝ:=fromBlocks 1 W 0 1

theorem shear_cancel (W : Matrix ι κ ℝ) : regressionShear W*regressionShear (-W)=1 := by
  simp [regressionShear,fromBlocks_multiply]

theorem shear_injective (W : Matrix ι κ ℝ) : Function.Injective (regressionShear W).vecMul := by
  intro x y he
  have hh:=congrArg (fun z=>z ᵥ* regressionShear (-W)) he
  simpa only [vecMul_vecMul,shear_cancel,vecMul_one] using hh

theorem regression_shear (V : Matrix ι ι ℝ) (H : Matrix κ κ ℝ) (W : Matrix ι κ ℝ) :
    regressionShear W*fromBlocks V 0 0 H*(regressionShear W)ᵀ=regressionCov V H W := by
  simp [regressionShear,regressionCov,fromBlocks_transpose,fromBlocks_multiply]

theorem regression_unshear (V : Matrix ι ι ℝ) (H : Matrix κ κ ℝ) (W : Matrix ι κ ℝ) :
    regressionShear (-W)*regressionCov V H W*(regressionShear (-W))ᵀ=fromBlocks V 0 0 H := by
  rw [←regression_shear,←Matrix.mul_assoc,←Matrix.mul_assoc,show regressionShear (-W)*regressionShear W=1 by simpa only [neg_neg] using shear_cancel (-W),Matrix.one_mul,
    Matrix.mul_assoc,←transpose_mul,show regressionShear (-W)*regressionShear W=1 by simpa only [neg_neg] using shear_cancel (-W),transpose_one,mul_one]

theorem regression_pd {V : Matrix ι ι ℝ} {H : Matrix κ κ ℝ} (hV : V.PosDef) (hH : H.PosDef) (W : Matrix ι κ ℝ) :
    (regressionCov V H W).PosDef :=
  (regression_shear V H W) ▸ congruence_posDef (block_pd hV hH) (shear_injective W)

theorem conditional_pd {V : Matrix ι ι ℝ} {H : Matrix κ κ ℝ} {W : Matrix ι κ ℝ} (h : (regressionCov V H W).PosDef) :
    V.PosDef := by
  have hh:=congruence_posDef h (shear_injective (-W))
  rw [regression_unshear] at hh
  exact hh.submatrix Sum.inl_injective

private theorem wishart_one {γ : Type*} [Fintype γ] [DecidableEq γ] (D R : Matrix γ γ ℝ) (hR : R.PosDef) :
    wishartCost 1 D R=divergence D R:=by simpa only [one_smul,one_mul] using cost_scale (G:=D) hR zero_lt_one

theorem regression_divergence {V : Matrix ι ι ℝ} {H T : Matrix κ κ ℝ} (hV : V.PosDef) (hH : H.PosDef) (hT : T.PosDef) (W : Matrix ι κ ℝ) :
    divergence (regressionCov V H W) (regressionCov V T W)=divergence H T := by
  have hb:=block_cost hV hV hH hT (1:ℝ)
  rw [wishart_one _ _ (block_pd hV hT),wishart_one _ _ hV,wishart_one _ _ hT,divergence_self hV,zero_add] at hb
  have h₀:=divergence_contrast (block_pd hV hH) (block_pd hV hT) (regressionShear W) (shear_injective W)
  rw [regression_shear,regression_shear,hb] at h₀
  have h₁:=divergence_contrast (regression_pd hV hH W) (regression_pd hV hT W) (regressionShear (-W)) (shear_injective (-W))
  rw [regression_unshear,regression_unshear,hb] at h₁
  exact le_antisymm h₀ h₁

def conditionalResidual (S : Full ι) := residualBlock (Fiber.value (MultiFace.diag S) (pt S))
def conditionalWeights (S : Full ι) := (MultiFace.diag S)⁻¹*ᵥ(pt S).2

theorem regression_original {S : Full ι} (hS : S.PosDef) :
    regressionCov (conditionalResidual S) (MultiFace.diag S) (regressionWeight (conditionalWeights S))=pullStudy S :=
  regression_at_gram hS.posSemidef (hS.submatrix (Option.some_injective ι)) rfl

theorem residual_original_positive {S : Full ι} (hS : S.PosDef) : (conditionalResidual S).PosDef := by
  apply conditional_pd (H:=MultiFace.diag S) (W:=regressionWeight (conditionalWeights S))
  rw [regression_original hS]
  exact hS.submatrix (studyIndex ι).injective

def extendedRegistry (F : Full ι) (D : Matrix ι ι ℝ) : Matrix (Unit⊕ι) (Unit⊕ι) ℝ :=
  regressionCov (conditionalResidual F) D (regressionWeight (conditionalWeights F))

theorem conditional_extension {F : Full ι} (hF : F.PosDef) {D : Matrix ι ι ℝ} (hD : D.PosDef) :
    (extendedRegistry F D).PosDef ∧
    divergence (pullStudy F) (extendedRegistry F D)=divergence (MultiFace.diag F) D :=
  ⟨regression_pd (residual_original_positive hF) hD _,by
    rw [←regression_original hF]
    exact regression_divergence (residual_original_positive hF) (hF.submatrix (Option.some_injective _)) hD _⟩

theorem unique_registry_lift {F S : Full ι} (hF : F.PosDef) (hS : S.PosDef)
    (hc : divergence F S≤divergence (MultiFace.diag F) (MultiFace.diag S)) :
    pullStudy S=extendedRegistry F (MultiFace.diag S) := by
  let X:=extendedRegistry F (MultiFace.diag S)
  let P:=selectRows (Sum.inr:ι→(Unit⊕ι))
  have hs : P*pullStudy S*Pᵀ=MultiFace.diag S:=select_block .. 
  have hf : P*pullStudy F*Pᵀ=MultiFace.diag F:=select_block ..
  have hx : P*X*Pᵀ=MultiFace.diag S:=select_block ..
  have hh:=conditional_extension hF (hS.submatrix (Option.some_injective _))
  have hi : Function.Injective P.vecMul:=by
    intro x y he;funext j
    have hl:=congrFun he (.inr j)
    simpa [P,selectRows,Matrix.vecMul,dotProduct] using hl
  apply unique_central_extension (G:=pullStudy F) (R:=pullStudy S) (S:=X) (hF.submatrix (studyIndex ι).injective) (hS.submatrix (studyIndex ι).injective) hh.1
    P hi (hs.trans hx.symm)
  · rw [hf,hs];exact (divergence_relabel hF hS (studyIndex ι)).le.trans hc
  · rw [hf,hs];exact hh.2.le

end
end ConfidenceBalls.Contact
