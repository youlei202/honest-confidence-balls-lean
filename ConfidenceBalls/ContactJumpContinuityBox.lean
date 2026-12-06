module

public import ConfidenceBalls.ContactJumpContinuityRate

/-! A common compact, positive-definite window for contact tuples on
locally bounded design families. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Matrix Set Real Filter MultiGaussian MultiFace TraceGaussian
open scoped Matrix Topology

noncomputable section

private theorem central_uniform {v₀ v μ U : ℝ} (h₀ : 0<v₀) (hv : v₀≤v) (hμ : 0<μ)
    {G T : DiagnosticMatrix} (hG : G.PosDef) (hT : T.PosDef) (htr : G.trace≤U) (hdet : μ≤G.det)
    (hc : v*divergence G T≤1) :
    T.trace≤2*Radial.upperRadius v₀ 0 1*U/v₀ ∧ v₀^2*exp (log μ-2-2/v₀)≤(v • T).det := by
  have hd := divergence_nonneg hG hT
  have hc' : v₀*divergence G T≤1 := (mul_le_mul_of_nonneg_right hv hd).trans hc
  have hc₁ : wishartCost v₀ G (v₀ • T)≤1 := by rw [cost_scale hT h₀];exact hc'
  have hq : 0≤Radial.upperRadius v₀ 0 1 := by have h:=Radial.upper_gt_mean h₀ (k:=0) le_rfl (u:=1) zero_lt_one;linarith
  have hdiag (j : Fin 2) : v₀*T j j≤Radial.upperRadius v₀ 0 1*U :=
    (label_central_cap hG (hT.smul h₀) h₀ hc₁ j).trans (mul_le_mul_of_nonneg_left htr hq)
  have he : 0≤(G⁻¹*T).trace := by
    obtain ⟨F,_,hF⟩:=factor_of_posDef hT
    have h:=cov_image Fᵀ hG.inv.posSemidef
    rw [transpose_transpose] at h
    rw [← hF,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
    exact h.trace_nonneg
  have hb : log μ-2-2/v₀≤log T.det := by
    have hh : divergence G T≤1/v₀ := (le_div_iff₀ h₀).mpr (by linarith only [hc'])
    simp only [divergence,Fintype.card_fin,Nat.cast_ofNat] at hh
    linarith only [hh,log_le_log hμ hdet,he,show 2/v₀=2*(1/v₀) by ring]
  constructor
  · apply (le_div_iff₀ h₀).mpr
    rw [Matrix.trace,Fin.sum_univ_two]
    simp only [Matrix.diag_apply]
    linarith only [hdiag 0,hdiag 1]
  · rw [Matrix.det_smul,Fintype.card_fin]
    exact mul_le_mul ((sq_le_sq₀ h₀.le (h₀.le.trans hv)).mpr hv)
      ((le_log_iff_exp_le hT.det_pos).mp hb) (exp_pos _).le (sq_nonneg _)

theorem local_common_box {v₀ v₁ μ U : ℝ} (h₀ : 0<v₀) (_h₁ : 0<v₁) (hμ : 0<μ) (hU : 0<U)
    (i j : Fin 2) (hij : i≠j) :
    ∃ S : Set (DiagnosticMatrix×ℝ), IsCompact S ∧ (∀z∈S,z.1.PosDef ∧ 0≤z.2) ∧
      ∀ {G : DiagnosticMatrix}, G.PosDef → ∀ {v : ℝ}, v₀≤v → v≤v₁ → G.trace≤U → μ≤G.det →
        commonDiagnostics (Fin 2) v G (registry i) (registry j)⊆S := by
  let R:=2*Radial.upperRadius v₀ 0 1*U/v₀
  let m:=v₀^2*exp (log μ-2-2/v₀)
  let V:=v₁*R+2*U
  let B:=2*V+4*U
  let S:=(cube (Fin 2) V ×ˢ Icc 0 B)∩{z : DiagnosticMatrix×ℝ | z.1.PosSemidef ∧ m≤z.1.det}
  have hm : 0<m := by dsimp [m];positivity
  have hR : 0≤R := by
    have hq := Radial.upper_gt_mean h₀ (k:=0) le_rfl (u:=1) zero_lt_one
    have : 0≤Radial.upperRadius v₀ 0 1 := by linarith
    dsimp [R];positivity
  refine ⟨S,((compact_cube V).prod isCompact_Icc).inter_right
    ((isClosed_setOfPred_posSemidef.preimage continuous_fst).inter (isClosed_le continuous_const continuous_fst.matrix_det)),?_,?_⟩
  · intro z hz
    exact ⟨hz.2.1.posDef_iff_det_ne_zero.mpr ((hm.trans_le hz.2.2).ne'),hz.1.2.1⟩
  · intro G hG v hv hvm htr hdet z hz
    obtain ⟨hH,hb,hN,hJ⟩:=hz
    have vp:=h₀.trans_le hv
    have hp (T : DiagnosticMatrix) (ht : T.PosDef) (hc : v*divergence G T≤1) :
        T.trace≤R ∧ m≤(v • T).det := central_uniform h₀ hv hμ hG ht htr hdet hc
    have hn:=rank_bounds (0:Fin 2) hG vp hp hH hb (registry i) hN
    have ne : registry j≠0 := by intro hf;have hh:=congrFun hf j;simp [registry] at hh
    have hf := (free_affine_support (0:Fin 2) vp hG hH ne).1
    have hr := rank_bounds (0:Fin 2) hG vp hp hH (le_max_left ..) (registry j) (hf.symm.le.trans hJ)
    have gd (q : Fin 2) : G q q≤U := (Finset.single_le_sum (f:=fun r=>G r r) (fun _ _=>hG.posSemidef.diag_nonneg) (Finset.mem_univ _)).trans htr
    have diag' (q : Fin 2) : z.1 q q≤V := by
      have hh : z.1 q q≤v*R+2*G q q := by
        by_cases he : q=i
        · exact hr.2.1 q (by subst q;simp [registry,hij])
        · exact hn.2.1 q (by simp [registry,he])
      dsimp only [V];linarith only [hh,mul_le_mul_of_nonneg_right hvm hR,gd q]
    have cube' := psd_cube hH.posSemidef (show (z.1-z.1).PosSemidef by rw [sub_self];exact Matrix.PosSemidef.zero) diag'
    have hbnd := hn.2.2 i (by simp [registry])
    exact ⟨⟨cube',hb,by dsimp only [B];linarith only [hbnd,diag' i,gd i]⟩,hH.posSemidef,hn.1⟩

end
end ConfidenceBalls.Contact
