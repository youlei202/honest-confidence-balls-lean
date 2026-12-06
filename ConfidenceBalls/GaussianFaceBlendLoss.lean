module

public import ConfidenceBalls.GaussianFaceStrictLower

/-! Removing the slack at a common diagnostic preserves the entire
convexified objective. For each affine center its loss under the
interpolated configuration dominates its original loss times t. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι Jd : Type*} [Fintype ι] [DecidableEq ι] [Fintype Jd]

omit [Fintype ι] [DecidableEq ι] in
theorem diag_blend (G S : Full ι) (τ t : ℝ) :
    diag (blend G S τ t)=blend (diag G) (diag S) τ t := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem pt_blend_sum (G : Full ι) (S : Jd→Full ι) (p : Jd→ℝ) (hp : ∑j,p j=1) (τ t : ℝ) :
    (∑j,p j • pt (blend G (S j) τ t)) =t • (∑j,p j • pt (S j))+(1-t*τ) • pt G := by
  have he (j : Jd) : pt (blend G (S j) τ t)=t•pt (S j)+(1-t*τ)•pt G := rfl
  simp only [he,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,hp,one_smul]
  congr 1
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

omit [DecidableEq ι] in
theorem vector_blend_loss (G H : Matrix ι ι ℝ) (P Q : Fiber.Point ι) (τ t : ℝ) (w : ι→ℝ) :
    Fiber.loss (blend G H τ t) (t•P+(1-t*τ)•Q) w=
    t*Fiber.loss H P w+(1-t*τ)*Fiber.loss G Q w := by
  simp only [blend,Fiber.loss,Gram.loss,Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,
    smul_eq_mul,add_dotProduct,smul_dotProduct,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul]
  ring

theorem blended_value {G : Full ι} (hG : G.PosDef) {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (Ds : Jd→Full ι) (p : Jd→ℝ) (hp : ∑j,p j=1) {τ t : ℝ} (ht : 0<t) (htτ : t*τ≤1) :
    t*Fiber.value H (∑j,p j•pt (Ds j)) ≤
      Fiber.value (blend (diag G) H τ t) (∑j,p j•pt (blend G (Ds j) τ t)) := by
  let P := ∑j,p j•pt (Ds j)
  let Ht := blend (diag G) H τ t
  let Pt := t•P+(1-t*τ)•pt G
  let w := Fiber.center Ht Pt
  have hHt : Ht.PosDef := (hH.smul ht).add_posSemidef ((hG.posSemidef.submatrix some).smul (sub_nonneg.mpr htτ))
  have hg : 0≤Fiber.loss (diag G) (pt G) w := by
    rw [fiber_loss hG.isHermitian.isSymm]
    exact Gram.loss_nonneg hG.posSemidef _
  rw [pt_blend_sum G Ds p hp]
  change t*Fiber.value H P≤Fiber.value Ht Pt
  rw [← Fiber.attains hHt Pt]
  change _≤Fiber.loss (blend (diag G) H τ t) (t•P+(1-t*τ)•pt G) w
  rw [vector_blend_loss]
  exact (mul_le_mul_of_nonneg_left (Fiber.lower hH P w) ht.le).trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr htτ) hg))

end
end ConfidenceBalls.MultiFace
