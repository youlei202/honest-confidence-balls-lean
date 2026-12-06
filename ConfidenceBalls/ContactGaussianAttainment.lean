module

public import ConfidenceBalls.ContactGaussianCompact

/-! Compact attainment of the greatest squared bias at which a reliable
label and a competing label have a common Gaussian diagnostic. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

def commonDiagnostics (η : Type*) [Fintype η] (τ : ℝ) (G : Matrix ι ι ℝ) (e f : ι→ℝ) :
    Set (Matrix ι ι ℝ × ℝ) :=
  {z | z.1.PosDef ∧ 0≤z.2 ∧ rankRate η τ G e z.2 z.1≤1 ∧ freeRate η τ G f z.1≤1}

theorem compact_common (a : η) {G : Matrix ι ι ℝ} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ)
    {e f : ι→ℝ} (hf : f≠0) (he : ∃i,e i=1) (hsep : ∀j,e j=0 ∨ f j=0) :
    IsCompact (commonDiagnostics η τ G e f) := by
  obtain ⟨R,m,hm,hp⟩:=central_bounds hG hτ
  obtain ⟨i,hi⟩:=he
  let V:=τ*R+2*G.trace
  let B:=2*V+4*G.trace
  have gd (j : ι) : G j j≤G.trace := Finset.single_le_sum (f := fun q=>G q q)
    (fun q _=>hG.posSemidef.diag_nonneg (i := q)) (Finset.mem_univ _)
  let K:=cube ι V ×ˢ Icc 0 B
  let S : Set (Matrix ι ι ℝ × ℝ):={z | z.1.PosSemidef ∧ m≤z.1.det ∧
    z∈rankHalfspaces η τ G e 1 ∧ z.1∈freeHalfspaces η τ G f 1}
  have closeS : IsClosed S := ((isClosed_setOfPred_posSemidef.preimage continuous_fst).inter
    ((isClosed_le continuous_const continuous_fst.matrix_det).inter
      ((closed_rankHalfspaces ..).inter ((closed_freeHalfspaces ..).preimage continuous_fst))))
  have heq : commonDiagnostics η τ G e f=K∩S := by
    ext z
    constructor
    · rintro ⟨hH,hb,hE,hF⟩
      have hh:=rank_bounds a hG hτ hp hH hb e hE
      let b':=freeLength τ G z.1 f
      have hb' : 0≤b':=le_max_left _ _
      have hR : rankRate η τ G f b' z.1≤1:= ((free_affine_support a hτ hG hH hf).1.symm.le.trans hF)
      have hd:=rank_bounds a hG hτ hp hH hb' f hR
      have diag (j : ι) : z.1 j j≤V := by
        rcases hsep j with hj | hj
        · exact (hh.2.1 j hj).trans (by dsimp [V];linarith only [gd j])
        · exact (hd.2.1 j hj).trans (by dsimp [V];linarith only [gd j])
      have hC:=psd_cube hH.posSemidef (show (z.1-z.1).PosSemidef by rw [sub_self];exact Matrix.PosSemidef.zero) diag
      have hB : z.2≤B := by dsimp [B];linarith only [hh.2.2 i hi,diag i,gd i]
      exact ⟨⟨hC,hb,hB⟩,hH.posSemidef,hh.1,(mem_rankHalfspaces a hτ hb hG hH e).mpr hE,
        (mem_freeHalfspaces a hτ hG hH hf).mpr hF⟩
    · rintro ⟨⟨_,hb,_⟩,hH,hd,hn,hc⟩
      have hh:=hH.posDef_iff_det_ne_zero.mpr ((hm.trans_le hd).ne')
      exact ⟨hh,hb,(mem_rankHalfspaces a hτ hb hG hh e).mp hn,(mem_freeHalfspaces a hτ hG hh hf).mp hc⟩
  rw [heq]
  exact ((compact_cube (ι := ι) V).prod isCompact_Icc).inter_right closeS

theorem positive_common (a : η) {G : Matrix ι ι ℝ} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ)
    (e f : ι→ℝ) : ∃ z∈commonDiagnostics η τ G e f, 0<z.2 := by
  let g:=Gram.loss G⁻¹ e
  have hg : 0≤g:=Gram.loss_nonneg hG.inv.posSemidef _
  let b:=(1+g)⁻¹
  have hb : 0<b := inv_pos.mpr (by linarith)
  have he:= (tiltedDiagnostic_cost a hτ hb.le hG hG e (0 : ι→ℝ)).1
  have hz : tiltedDiagnostic τ b G (0 : ι→ℝ)=τ • G := by simp [tiltedDiagnostic,spike]
  have hminus : Gram.loss G⁻¹ (0-e)=g := by simp [g,Gram.loss,Matrix.mulVec_neg]
  rw [hz,divergence_self hG,hminus] at he
  have hc:= (central_trial a hτ hG hG f).2
  rw [divergence_self hG,mul_zero] at hc
  refine ⟨(τ • G,b),⟨hG.smul hτ,hb.le,he.trans ?_,hc.trans zero_le_one⟩,hb⟩
  have heq : (1+g)*b=1 := mul_inv_cancel₀ (by linarith)
  nlinarith only [heq,hb.le]

theorem greatest_common (a : η) {G : Matrix ι ι ℝ} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ)
    {e f : ι→ℝ} (hf : f≠0) (he : ∃i,e i=1) (hsep : ∀j,e j=0 ∨ f j=0) :
    ∃ z∈commonDiagnostics η τ G e f, 0<z.2 ∧ ∀ w∈commonDiagnostics η τ G e f, w.2≤z.2 := by
  obtain ⟨y,hy,hpos⟩:=positive_common a hG hτ e f
  obtain ⟨z,hz,hmax⟩:=(compact_common a hG hτ hf he hsep).exists_isMaxOn ⟨y,hy⟩ continuous_snd.continuousOn
  exact ⟨z,hz,hpos.trans_le (isMaxOn_iff.mp hmax y hy),isMaxOn_iff.mp hmax⟩

end
end ConfidenceBalls.Contact
