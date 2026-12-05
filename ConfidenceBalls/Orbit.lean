module

public import ConfidenceBalls.Studies
public import Mathlib.Analysis.Matrix.Order

/-! Block-Gram representation of the noncentral cost for any fixed number
of diagnostic columns. Two factors always fit in twice as many rows as
there are diagnostics, including for singular bias Grams. -/

@[expose] public section

namespace ConfidenceBalls.Orbit

open Matrix Set
open scoped MatrixOrder

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

def combined (Y M : Matrix ρ ι ℝ) : Matrix ρ (ι ⊕ ι) ℝ := fun r => Sum.elim (Y r) (M r)

def joint (Y M : Matrix ρ ι ℝ) := Studies.diagGram (combined Y M)
def squaredDifference (Y M : Matrix ρ ι ℝ) := ∑ i, ∑ r, (Y r i-M r i)^2

def penalty (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : ℝ :=
  ∑ i, (S (.inl i) (.inl i) + S (.inr i) (.inr i) - 2*S (.inl i) (.inr i))

omit [Fintype ι] in
theorem joint_blocks (Y M : Matrix ρ ι ℝ) :
    (joint Y M).submatrix Sum.inl Sum.inl = Studies.diagGram Y ∧
    (joint Y M).submatrix Sum.inr Sum.inr = Studies.diagGram M := ⟨rfl,rfl⟩

theorem penalty_eq (Y M : Matrix ρ ι ℝ) :
    penalty (joint Y M) = squaredDifference Y M := by
  unfold penalty squaredDifference
  apply Finset.sum_congr rfl
  intro i _
  simp only [joint,Studies.diagGram,Matrix.mul_apply,Matrix.transpose_apply,combined,
    Sum.elim_inl,Sum.elim_inr,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- Exactly the positive semidefinite block matrices are realizable as the
joint Gram of two factors with at most 2K rows. -/
theorem realizable_iff {S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} :
    S.PosSemidef ↔ ∃ Y M : Matrix (ι ⊕ ι) ι ℝ, joint Y M = S := by
  classical
  constructor
  · intro hs
    let A := CFC.sqrt S
    refine ⟨(fun i j => A i (.inl j)),(fun i j => A i (.inr j)),?_⟩
    have hc : combined (fun i j => A i (.inl j)) (fun i j => A i (.inr j)) = A := by
      ext i j
      cases j <;> rfl
    unfold joint Studies.diagGram
    rw [hc]
    have hsym : A.IsSymm := (CFC.sqrt_nonneg S).isSelfAdjoint.isHermitian.isSymm
    rw [hsym.eq]
    exact CFC.sqrt_mul_sqrt_self S hs.nonneg
  · rintro ⟨Y,M,rfl⟩
    exact Studies.diagnostic_gram_psd _

/-- The same set of cost values is obtained from the factor program or
from its positive semidefinite block-Gram representation. The free positive
definite central Gram is T and W is its central Wishart cost. -/
theorem cost_sets (H B : Matrix ι ι ℝ) (W : Matrix ι ι ℝ → ℝ) :
    {r : ℝ | ∃ (T : Matrix ι ι ℝ) (Y M : Matrix (ι ⊕ ι) ι ℝ),
      T.PosDef ∧ Studies.diagGram Y+T=H ∧ Studies.diagGram M=B ∧ W T+squaredDifference Y M/2=r}
    = {r : ℝ | ∃ (T : Matrix ι ι ℝ) (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ),
      T.PosDef ∧ S.PosSemidef ∧ S.submatrix Sum.inl Sum.inl+T=H ∧
      S.submatrix Sum.inr Sum.inr=B ∧ W T+penalty S/2=r} := by
  ext r
  constructor
  · rintro ⟨T,Y,M,hT,hH,hB,rfl⟩
    exact ⟨T,joint Y M,hT,realizable_iff.mpr ⟨Y,M,rfl⟩,
      (joint_blocks Y M).1 ▸ hH,(joint_blocks Y M).2 ▸ hB,by rw [penalty_eq]⟩
  · rintro ⟨T,S,hT,hS,hH,hB,rfl⟩
    obtain ⟨Y,M,rfl⟩ := realizable_iff.mp hS
    exact ⟨T,Y,M,hT,hH,hB,by rw [penalty_eq]⟩

end
end ConfidenceBalls.Orbit
