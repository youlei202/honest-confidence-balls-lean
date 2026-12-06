module

public import ConfidenceBalls.GaussianFaceCoordinates

/-! The covariance of a common-diagnostic regression is exactly the
candidate joint Gram. Its residual variance and conditional weights are
the Schur complement and its optimizer in the manuscript. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def residualBlock (v : ℝ) : Matrix Unit Unit ℝ := fun _ _=>v

theorem regression_at_gram {S : Full ι} (hS : S.PosSemidef) {H : Matrix ι ι ℝ}
    (hH : H.PosDef) (he : diag S=H) :
    regressionCov (residualBlock (Fiber.value H (pt S))) H
      (regressionWeight (H⁻¹ *ᵥ (pt S).2)) =pullStudy S := by
  let b := (pt S).2
  let w := H⁻¹ *ᵥ b
  let W := regressionWeight w
  have hw (i : ι) : (W*H) () i=b i := by
    have hh := congrFun (Gram.solve hH b) i
    change (∑j,w j*H j i)=b i
    change (∑j,H i j*w j)=b i at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hH.isHermitian.isSymm.apply j i,mul_comm]
  have hw' (i : ι) : (H*Wᵀ) i ()=b i := by
    exact congrFun (Gram.solve hH b) i
  have hww : (W*H*Wᵀ) () ()=Gram.loss H⁻¹ b := by
    change (∑ j,(W*H) () j*w j)=b ⬝ᵥ w
    simp only [hw,dotProduct]
  ext i j
  rcases i with ⟨⟩|i <;> rcases j with ⟨⟩|j
  · change Fiber.value H (pt S)+(W*H*Wᵀ) () ()=S none none
    rw [hww];exact sub_add_cancel _ _
  · change (W*H) () j=S none (some j)
    rw [hw];exact hS.isHermitian.isSymm.apply _ _
  · exact hw' i
  · exact (congrFun (congrFun he i) j).symm

theorem residual_psd {V : Matrix Unit Unit ℝ} {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (W : Matrix Unit ι ℝ) (hS : (regressionCov V H W).PosSemidef) : V.PosSemidef := by
  let _ := hH.isUnit.invertible
  have ht : (W*H)ᴴ=H*Wᵀ := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial,hH.isHermitian.isSymm.eq]
  have hfull : (fromBlocks (V+W*H*Wᵀ) (W*H) (W*H)ᴴ H).PosSemidef := by rwa [ht]
  have hh := (Matrix.PosDef.fromBlocks₂₂ (V+W*H*Wᵀ) (W*H) hH).mp hfull
  rw [ht,Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
    ← Matrix.mul_assoc,add_sub_cancel_right] at hh
  exact hh

theorem residual_psd_at_gram {S : Full ι} (hS : S.PosSemidef) {H : Matrix ι ι ℝ}
    (hH : H.PosDef) (he : diag S=H) : (residualBlock (Fiber.value H (pt S))).PosSemidef := by
  apply residual_psd hH (regressionWeight (H⁻¹ *ᵥ (pt S).2))
  rw [regression_at_gram hS hH he]
  exact hS.submatrix _

end
end ConfidenceBalls.MultiFace
