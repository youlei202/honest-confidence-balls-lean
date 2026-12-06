module

public import ConfidenceBalls.GaussianMeanReduction

/-! The covariance in the reduced Gaussian mean experiment equals the
minimum variance over all unbiased linear estimates of a given contrast. -/

@[expose] public section

namespace ConfidenceBalls.GaussianMeanReduction

open Matrix MeasureTheory ProbabilityTheory MultiGaussian MultiFace TraceGaussian

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem optimal_contrast {G : Matrix ι ι ℝ} (hG : G.PosDef) {A : Matrix ι κ ℝ}
    (h : (precision G A).PosDef) (e : κ→ℝ) :
    let l:=(readout G A)ᵀ*ᵥe
    Aᵀ*ᵥl=e ∧ Gram.loss G l=Gram.loss (covariance G A) e ∧
      ∀w : ι→ℝ,Aᵀ*ᵥw=e→Gram.loss (covariance G A) e≤Gram.loss G w := by
  let L:=readout G A
  let C:=covariance G A
  let l:=Lᵀ*ᵥe
  have hc : C.PosDef:=h.inv
  have hl : Aᵀ*ᵥl=e:=by change Aᵀ*ᵥ(Lᵀ*ᵥe)=_;rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,readout_left h,Matrix.transpose_one,Matrix.one_mulVec]
  have hg : G*Lᵀ=A*C:=by
    simpa only [transpose_mul,transpose_transpose,hG.isHermitian.isSymm.eq,hc.isHermitian.isSymm.eq] using
      congrArg Matrix.transpose (show L*G=C*Aᵀ from readout_cov hG A)
  have he : G*ᵥl=A*ᵥ(C*ᵥe):=by change G*ᵥ(Lᵀ*ᵥe)=_;rw [Matrix.mulVec_mulVec,hg,← Matrix.mulVec_mulVec]
  have cross (w : ι→ℝ) (hw : Aᵀ*ᵥw=e) : w ⬝ᵥ (G*ᵥl)=Gram.loss C e := by
    rw [he,← Matrix.dotProduct_transpose_mulVec A (C*ᵥe) w,hw,dotProduct_comm]
    rfl
  refine ⟨hl,cross l hl,?_⟩
  intro w hw
  have hs:=Gram.symm_pair hG.isHermitian.isSymm l w
  have hn:=Gram.loss_nonneg hG.posSemidef (w-l)
  unfold Gram.loss at hn
  rw [Matrix.mulVec_sub,dotProduct_sub,sub_dotProduct,sub_dotProduct,hs,cross w hw,cross l hl] at hn
  change Gram.loss C e≤w ⬝ᵥ (G*ᵥw)
  linarith

end
end ConfidenceBalls.GaussianMeanReduction
