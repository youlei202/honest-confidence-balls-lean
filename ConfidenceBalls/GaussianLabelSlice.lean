module

public import ConfidenceBalls.GaussianLabelProjection

/-! The projection of a full reliability-face slice is exactly its
diagnostic mean-configuration sublevel. Conditional Gaussian extension
preserves the rate for every positive definite design. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology MatrixOrder

noncomputable section

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq η]

omit [DecidableEq η] in
theorem extend_slice {G : Full ι} (hG : G.PosDef) {τ z : ℝ} (hτ : 0<τ) (A : Finset ι) {H B : Matrix ι ι ℝ}
    (hclean : ∀j∈A,B j j=0) (hn : orbitAccept η (diag G) τ z H B) :
    ∃ S : Full ι,jointAccept (incl A) G τ z S ∧ diag S=H := by
  let P:=selectRows (Option.some : ι→Option ι)
  have he : P*G*Pᵀ=diag G:=select_block some G
  have hD : (P*G*Pᵀ).PosDef:=he ▸ hG.submatrix (Option.some_injective ι)
  let R:=extendWeight G P
  have hr : P*R=1:=extended_identity P hD
  obtain ⟨T,Y,M,hT,hY,hM,hc⟩:=hn
  obtain ⟨U,hU,hTU,hcost⟩:=extend_covariance hG P hD hT hτ
  rw [he] at hcost
  let M₀:=freeRows M
  let Z:=(Y-M)*Rᵀ+M₀
  let S:=Zᵀ*Z+U
  have hres : Z-M₀=(Y-M)*Rᵀ:=add_sub_cancel_right ..
  have hmean : M₀*Pᵀ=M := by
    ext r j
    simp [M₀,P,freeRows,selectRows,Matrix.mul_apply]
  have hZ : Z*Pᵀ=Y := by
    change ((Y-M)*Rᵀ+M₀)*Pᵀ=_
    rw [Matrix.add_mul,Matrix.mul_assoc,← transpose_mul,hr,transpose_one,Matrix.mul_one,hmean,sub_add_cancel]
  have hd : diag S=H := by
    rw [diag,← select_block some S]
    change P*(Zᵀ*Z+U)*Pᵀ=_
    rw [Matrix.mul_add,Matrix.add_mul,hTU,← hY]
    have eq : P*(Zᵀ*Z)*Pᵀ=(Z*Pᵀ)ᵀ*(Z*Pᵀ) := by simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
    rw [eq,hZ]
  have hor : orbitAccept η G τ z S (M₀ᵀ*M₀) := by
    refine ⟨U,Z,M₀,hU,rfl,rfl,?_⟩
    rw [hres]
    have hrow (r : η) : ((Y-M)*Rᵀ) r=R*ᵥ((Y-M) r) := by
      funext i
      exact dotProduct_comm _ _
    have hl (r : η) : Gram.loss G⁻¹ (((Y-M)*Rᵀ) r)=Gram.loss (diag G)⁻¹ ((Y-M) r) := by
      rw [hrow,← he];exact extended_mahalanobis hG P hD _
    simp only [hl]
    linarith only [hc,hcost]
  refine ⟨S,joint_of_orbit hG (incl A) (incl_injective A) (fun j=>?_) hor,hd⟩
  cases j with
  | none=>change ∑r,0*(0:ℝ)=0;simp
  | some j=>exact (congrArg (fun V : Matrix ι ι ℝ=>V j j) hM).trans (hclean j j.2)

theorem clean_orbit_of_joint {G S : Matrix ι ι ℝ} (hG : G.PosDef) (f : κ→ι) (hf : Function.Injective f)
    {τ z : ℝ} (h : jointAccept f G τ z S) :
    ∃ M : Matrix ι ι ℝ, (∀r j,M r (f j)=0) ∧ orbitAccept ι G τ z S (Mᵀ*M) := by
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
  have hm : M*Aᵀ=0 := by
    dsimp only [M];rw [Matrix.sub_mul,faceCorrection_contrast G A hA Q];exact sub_self _
  refine ⟨M,(select_columns_iff f M).mp hm,T,Y,M,ht,by rw [hY,sub_add_cancel],rfl,?_⟩
  rw [← trace_row_losses,show Y-M=faceCorrection G A Q by dsimp [M];abel,faceCorrection_cost hG A hA Q,hQ]
  simpa only [A,select_block] using hc

theorem project_slice {G S : Full ι} (hG : G.PosDef) {τ z : ℝ} (hτ : 0<τ) (A : Finset ι)
    (hj : jointAccept (incl A) G τ z S) :
    ∃ M : Matrix (Option ι) ι ℝ, (∀r j,j∈A→M r j=0) ∧ orbitAccept (Option ι) (diag G) τ z (diag S) (Mᵀ*M) := by
  obtain ⟨M,hm,ho⟩:=clean_orbit_of_joint hG (incl A) (incl_injective A) hj
  let W:=M.submatrix id some
  refine ⟨W,(fun r j h=>hm r (some ⟨j,h⟩)),?_⟩
  exact orbit_marginal hG some (Option.some_injective ι) hτ ho

end
end ConfidenceBalls.MultiFace
