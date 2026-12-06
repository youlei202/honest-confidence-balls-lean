module

public import ConfidenceBalls.GaussianOrbitTransport

/-! A prescribed finite factor at the limiting configuration has convergent
exact representatives for each perturbed nominal Gram. The row extension
is fixed across the sequence, including all changes of rank. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter TraceGaussian
open scoped RealInnerProductSpace Topology MatrixOrder

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

open scoped Matrix.Norms.L2Operator in
omit [DecidableEq η] in
theorem lift_bias_factors {α : Type*} {l : Filter α} {B : Matrix ι ι ℝ} (M : Matrix η ι ℝ)
    (hM : Mᵀ*M=B) (Bs : α→Matrix ι ι ℝ) (hBs : ∀z,(Bs z).PosSemidef) (hb : Tendsto Bs l (𝓝 B)) :
    ∃ ms : α→Matrix (η ⊕ ι) ι ℝ, (∀z,(ms z)ᵀ*ms z=Bs z) ∧
      Tendsto ms l (𝓝 (OrbitPadding.stack M (0 : Matrix ι ι ℝ))) := by
  have hp : B.PosSemidef := hM ▸ Studies.diagnostic_gram_psd M
  let root (T : Matrix ι ι ℝ):=OrbitPadding.stack (0 : Matrix η ι ℝ) (CFC.sqrt T)
  have sgram (X : Matrix η ι ℝ) (Y : Matrix ι ι ℝ) :
      (OrbitPadding.stack X Y)ᵀ*OrbitPadding.stack X Y=Xᵀ*X+Yᵀ*Y := OrbitPadding.stack_gram X Y
  have gram (T : Matrix ι ι ℝ) (h : T.PosSemidef) : (root T)ᵀ*root T=T := by
    dsimp only [root]
    rw [sgram,Matrix.transpose_zero,Matrix.zero_mul,zero_add,
      (CFC.sqrt_nonneg T).isSelfAdjoint.isHermitian.isSymm.eq]
    exact CFC.sqrt_mul_sqrt_self T h.nonneg
  let target:=OrbitPadding.stack M (0 : Matrix ι ι ℝ)
  have ht : targetᵀ*target=B := by dsimp only [target];rw [sgram,Matrix.transpose_zero,Matrix.zero_mul,add_zero,hM]
  obtain ⟨u,hu⟩:=align_factors ((gram B hp).trans ht.symm)
  refine ⟨fun z=>turnFactor u (root (Bs z)),fun z=>(turnFactor_gram _ _).trans (gram _ (hBs z)),?_⟩
  have hwithin : Tendsto Bs l (𝓝[{x : Matrix ι ι ℝ | 0≤x}] B) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb,Eventually.of_forall fun z=>(hBs z).nonneg⟩
  have hs:=(CFC.continuousOn_sqrt (A := Matrix ι ι ℝ) (x := B) hp.nonneg).tendsto.comp hwithin
  have hc : Continuous (fun T : Matrix ι ι ℝ=>OrbitPadding.stack (0 : Matrix η ι ℝ) T) := by
    apply continuous_pi;intro i;cases i <;> apply continuous_pi <;> intro j
    · exact continuous_const
    · exact (continuous_apply _).comp (continuous_apply _)
  have hroot : Tendsto (fun z=>root (Bs z)) l (𝓝 (root B)):=hc.continuousAt.tendsto.comp hs
  change Tendsto _ l (𝓝 target)
  rw [← hu]
  exact (continuous_turnFactor u).continuousAt.tendsto.comp hroot

end
end ConfidenceBalls.MultiGaussian
