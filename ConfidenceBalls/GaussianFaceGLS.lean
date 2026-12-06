module

public import ConfidenceBalls.GaussianFaceRules

/-! The Schur complement used in anchor-and-differences coordinates is
the generalized least-squares objective of the original study Gram. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem study_weights (w : ι→ℝ) (i : Option ι) :
    ((delta ι)ᵀ *ᵥ weights w) i=i.elim (1-∑j,w j) w := by
  cases i with
  | none=>simp [Matrix.mulVec,dotProduct,Fintype.sum_option,weights,delta];ring
  | some j=>simp [Matrix.mulVec,dotProduct,Fintype.sum_option,weights,delta]

theorem study_weights_affine (w : ι→ℝ) : Gram.AffineWeight ((delta ι)ᵀ*ᵥweights w) := by
  simp [Gram.AffineWeight,dotProduct,Fintype.sum_option,study_weights]

theorem recover_weights (w : Option ι→ℝ) (hw : Gram.AffineWeight w) :
    (delta ι)ᵀ *ᵥ weights (fun j=>w (some j))=w := by
  have he : w none+∑j,w (some j)=1 := by simpa [Gram.AffineWeight,dotProduct,Fintype.sum_option] using hw
  funext i;cases i with
  | none=>rw [study_weights];change 1-∑j,w (some j)=w none;linarith
  | some j=>exact study_weights _ _

theorem gls_loss {S : Full ι} (hS : S.PosDef) (w : ι→ℝ) :
    Fiber.loss (diag (diffCov S)) (pt (diffCov S)) w=Gram.loss S ((delta ι)ᵀ *ᵥ weights w) := by
  have hs : (diffCov S).PosDef:=congruence_posDef hS (delta_injective (ι := ι))
  rw [fiber_loss hs.isHermitian.isSymm]
  unfold Gram.loss diffCov
  simp only [← Matrix.mulVec_mulVec]
  rw [dotProduct_comm ((delta ι)ᵀ *ᵥ weights w) _,Matrix.dotProduct_transpose_mulVec]

theorem study_gls {S : Full ι} (hS : S.PosDef) :
    Fiber.value (diag (diffCov S)) (pt (diffCov S))=Gram.value S := by
  let H:=diag (diffCov S)
  let P:=pt (diffCov S)
  have hD : (diffCov S).PosDef:=congruence_posDef hS (delta_injective (ι := ι))
  have hH : H.PosDef:=hD.submatrix (Option.some_injective ι)
  apply le_antisymm
  · let w:=Gram.weights S
    refine (Fiber.lower hH P (fun j=>w (some j))).trans_eq ?_
    rw [gls_loss hS,recover_weights w (Gram.weights_affine hS),Gram.loss_weights hS]
  · have hh:=Gram.optimal hS (study_weights_affine (Fiber.center H P))
    rw [← gls_loss hS] at hh
    exact hh.trans_eq (Fiber.attains hH P)

end
end ConfidenceBalls.MultiFace
