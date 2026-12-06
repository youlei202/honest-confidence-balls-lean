module

public import ConfidenceBalls.GaussianSchurBlocks
public import ConfidenceBalls.MultiGaussianRate

/-! Selection matrices express zero-mean reliability constraints in the
coordinates of the exact Gaussian lower bound. Their costs coincide
with the principal-block costs of the face program. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι κ η ρ : Type*} [Fintype ι] [Fintype κ] [Fintype η] [Fintype ρ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq η]

def selectRows (f : κ → ι) : Matrix κ ι ℝ := fun i j=>if f i=j then 1 else 0

omit [Fintype κ] [DecidableEq κ] in
theorem select_block (f : κ→ι) (G : Matrix ι ι ℝ) :
    selectRows f*G*(selectRows f)ᵀ=G.submatrix f f := by
  ext i j;simp [selectRows,Matrix.mul_apply]

omit [Fintype ρ] [Fintype κ] [DecidableEq κ] in
theorem select_columns_iff (f : κ→ι) (m : Matrix ρ ι ℝ) :
    m*(selectRows f)ᵀ=0 ↔ ∀r j,m r (f j)=0 := by
  constructor
  · intro hm r j
    simpa [selectRows,Matrix.mul_apply] using congrFun (congrFun hm r) j
  · intro hm
    ext r j
    simpa [selectRows,Matrix.mul_apply] using hm r j

theorem divergence_relabel {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) (e : κ ≃ ι) :
    divergence (G.submatrix e e) (T.submatrix e e)=divergence G T := by
  apply le_antisymm (divergence_marginal hG hT e e.injective)
  have he := divergence_marginal (hG.submatrix e.injective) (hT.submatrix e.injective) e.symm e.symm.injective
  simpa only [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id] using he

def faceRead (f : η→Option ι) : Matrix η (Col ι) ℝ := selectRows ((studyIndex ι).symm ∘ f)

omit [Fintype η] [DecidableEq η] in
theorem faceRead_block (f : η→Option ι) (G : Full ι) :
    faceRead f*pullStudy G*(faceRead f)ᵀ=G.submatrix f f := by
  rw [faceRead,select_block,pullStudy,Matrix.submatrix_submatrix]
  congr 1 <;> ext x <;> simp [Function.comp_def]

omit [Fintype ρ] [Fintype η] [DecidableEq η] in
theorem faceRead_zero (f : η→Option ι) (m : Matrix ρ (Col ι) ℝ) :
    m*(faceRead f)ᵀ=0 ↔ ∀r j,m r ((studyIndex ι).symm (f j))=0 :=
  select_columns_iff _ _

end
end ConfidenceBalls.MultiFace
