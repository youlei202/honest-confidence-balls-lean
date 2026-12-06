module

public import ConfidenceBalls.MultiGaussianFaceRetain

/-! Exact loss and normalization for the physical center computed from
the trusted observation and the retained differences. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

def weights (w : ι→ℝ) (i : Option ι) := i.elim 1 w

omit [DecidableEq ι] in
theorem fiber_loss {S : Full ι} (hS : S.IsSymm) (w : ι→ℝ) :
    Fiber.loss (diag S) (pt S) w=Gram.loss S (weights w) := by
  have he (j : ι) : S none (some j)=S (some j) none := hS.apply _ _
  simp [Fiber.loss,Gram.loss,Matrix.mulVec,dotProduct,Fintype.sum_option,weights,diag,pt,
    mul_add,Finset.sum_add_distrib,he]
  have hc : ∑i, w i*S (some i) none=∑i,S (some i) none*w i :=
    Finset.sum_congr rfl fun _ _=>mul_comm ..
  linarith

omit [DecidableEq ι] in
theorem loss_proxy (G S : Matrix ι ι ℝ) (hG : G.PosSemidef) {τ v p : ℝ} (ht : p*v≤τ)
    (w : ι→ℝ) : p*Gram.loss S w≤Gram.loss (proxy G τ v p S) w := by
  rw [proxy,Gram.loss,Gram.loss,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht) (Gram.loss_nonneg hG w))

def estimate (X : σ→Option ι→ℝ) (I : Finset ι) (w : I→ℝ) (r : σ) :=
  X r none+∑j : I,X r (some j.val)*w j

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
theorem actual_loss (X : σ→Option ι→ℝ) (I : Finset ι) (w : I→ℝ) (L : ℝ) :
    Gram.loss (design (scaledGram L X) I) (weights w)=L⁻¹*GaussianNorm.normSq (estimate X I w) := by
  let Y:=Matrix.of (columns (incl I) X)
  have he : design (scaledGram L X) I=L⁻¹ • (Yᵀ*Y) := by
    ext i j;change L⁻¹*scatter X (incl I i) (incl I j)=L⁻¹*(Yᵀ*Y) i j
    simp [scatter_entry,Y,Matrix.mul_apply,columns]
  have hw : Y*ᵥ(weights w)=estimate X I w := by
    funext r
    simp [Matrix.mulVec,dotProduct,Fintype.sum_option,estimate,weights,Y,columns,incl]
  rw [he,Gram.loss,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec,hw]
  simp [dotProduct,GaussianNorm.normSq,pow_two]

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
theorem normalized_loss_le {G : Full ι} (hG : G.PosDef) (X : σ→Option ι→ℝ)
    (I : Finset ι) (w : I→ℝ) {τ v p L : ℝ} (ht : p*v≤τ) (hL : 0<L) :
    p*(GaussianNorm.normSq (estimate X I w)/L)≤
      Fiber.loss (diag (design (proxy G τ v p (scaledGram L X)) I))
        (pt (design (proxy G τ v p (scaledGram L X)) I)) w := by
  classical
  have hs : (scaledGram L X).PosSemidef := by
    unfold scaledGram;rw [scatter_matrix]
    exact (Studies.diagnostic_gram_psd (Matrix.of X)).smul (inv_nonneg.mpr hL.le)
  have hsym : (design (proxy G τ v p (scaledGram L X)) I).IsSymm :=
    ((hs.isHermitian.isSymm.smul p).add (hG.isHermitian.isSymm.smul (τ-p*v))).submatrix _
  rw [fiber_loss hsym]
  have hh:=loss_proxy (design G I) (design (scaledGram L X) I) (hG.posSemidef.submatrix _) ht (weights w)
  rw [actual_loss] at hh
  have he : design (proxy G τ v p (scaledGram L X)) I=proxy (design G I) τ v p (design (scaledGram L X) I) := by ext i j;rfl
  rw [he,div_eq_inv_mul]
  exact hh

end
end ConfidenceBalls.MultiFace
