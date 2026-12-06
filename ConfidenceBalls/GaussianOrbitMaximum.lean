module

public import ConfidenceBalls.GaussianOrbitPrecision
public import ConfidenceBalls.GaussianFaceMaximum

/-! The configuration program is a genuine maximum for every positive
semidefinite bias Gram. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology MatrixOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem typical_configuration {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1)
    {τ : ℝ} (hτ : 0<τ) {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    ∃ z∈configurationValues G τ B,0≤z := by
  let M:=CFC.sqrt B
  have hm : Mᵀ*M=B:=by
    rw [show Mᵀ=M from (CFC.sqrt_nonneg B).isSelfAdjoint.isHermitian.isSymm.eq]
    exact CFC.sqrt_mul_sqrt_self _ hB.nonneg
  let S:=τ•G+freeGram M
  have hc : jointAccept (anchorOnly ι) G τ 1 S:=add_free_closed M (typical_accept hG _ hτ)
  have he : diag S=τ•(1 : Matrix ι ι ℝ)+B:=by
    change τ•diag G+diag (freeGram M)=_
    rw [hwhite,diag_freeGram,hm]
  have hD : diagnosticAccept τ 1 (diag S) B := by
    apply diagnostic_of_orbit (η := ι)
    refine ⟨τ•1,M,M,Matrix.PosDef.one.smul hτ,?_,hm,?_⟩
    · rw [hm,he,add_comm]
    · simp [cost_scale Matrix.PosDef.one hτ,divergence_self Matrix.PosDef.one,Gram.loss,dotProduct]
  have hp : S.PosDef:=(hG.smul hτ).add_posSemidef (Studies.diagnostic_gram_psd (freeRows M))
  have hd : (diag S).PosDef:=hp.submatrix (Option.some_injective ι)
  refine ⟨_,⟨S,hc,hD,rfl⟩,?_⟩
  rw [← Fiber.attains hd (pt S),fiber_loss hp.isHermitian.isSymm]
  exact Gram.loss_nonneg hp.posSemidef _

theorem attained_configuration {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1)
    {τ : ℝ} (hτ : 0<τ) {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    IsGreatest (configurationValues G τ B) (configurationValue G τ B) := by
  let b:=∑i,|B i i|
  have hb : 0≤b:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  have bound (i : ι) : B i i≤b:=(le_abs_self _).trans (Finset.single_le_sum (fun j _=>abs_nonneg (B j j)) (Finset.mem_univ i))
  have he : configurationValues G τ B=Prod.snd '' (valueGraph G τ b∩{z | z.1=B}) := by
    ext x;constructor
    · intro hx;exact ⟨(B,x),⟨⟨bound,hx⟩,rfl⟩,rfl⟩
    · rintro ⟨⟨B',z⟩,⟨⟨_,hz⟩,rfl⟩,rfl⟩;exact hz
  have hk : IsCompact (configurationValues G τ B):=he ▸ ((compact_valueGraph hG hτ hb).inter_right
    (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  obtain ⟨z,hz,h0⟩:=typical_configuration hG hwhite hτ hB
  have hh:=hk.isGreatest_sSup ⟨z,hz⟩
  have hin : IsGreatest (insert (0:ℝ) (configurationValues G τ B)) (sSup (configurationValues G τ B)) :=
    ⟨mem_insert_of_mem _ hh.1,fun y hy=>by rcases mem_insert_iff.mp hy with rfl|h;exact h0.trans (hh.2 hz);exact hh.2 h⟩
  unfold configurationValue;rw [hin.csSup_eq];exact hh

end
end ConfidenceBalls.MultiFace
