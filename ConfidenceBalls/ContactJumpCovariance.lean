module

public import ConfidenceBalls.ContactJumpContinuity
public import ConfidenceBalls.GaussianLabelRegimes

/-! Adding independent Gaussian noise preserves feasibility after adding
its typical scatter. As a result the identification threshold is
monotone in covariance and positively homogeneous. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Matrix Set Real MultiGaussian MultiFace TraceGaussian LabelReflection
open scoped Matrix MatrixOrder Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

private theorem append_identity_injective (F : Matrix ι ι ℝ) :
    Function.Injective (fromCols (1:Matrix ι ι ℝ) F).vecMul := by
  let A:=fromCols (1:Matrix ι ι ℝ) F
  let R:=fromRows (1:Matrix ι ι ℝ) (0:Matrix ι ι ℝ)
  have he : A*R=1 := by simp [A,R,fromCols_mul_fromRows]
  intro x y h
  have hh:=congrArg (fun z=>z ᵥ* R) h
  change (x ᵥ* A) ᵥ* R=(y ᵥ* A) ᵥ* R at hh
  simpa only [vecMul_vecMul,he,vecMul_one] using hh

private theorem noise_projection (F G : Matrix ι ι ℝ) (v : ℝ) :
    let A:=fromCols (1:Matrix ι ι ℝ) F
    A*fromBlocks G (0:Matrix ι ι ℝ) 0 (v • (1:Matrix ι ι ℝ))*Aᵀ=G+v • (F*Fᵀ) := by
  simp [fromCols_mul_fromBlocks,transpose_fromCols,fromCols_mul_fromRows]

private theorem add_noise_inequalities {G T E : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) (hE : E.PosSemidef)
    {v : ℝ} (hv : 0<v) :
    wishartCost v (G+E) (T+v • E)≤wishartCost v G T ∧ ∀ x : ι→ℝ,Gram.loss (G+E)⁻¹ x≤Gram.loss G⁻¹ x := by
  let I:= (1:Matrix ι ι ℝ)
  let F:=CFC.sqrt E
  let A:=fromCols I F
  let D:=fromBlocks G (0:Matrix ι ι ℝ) 0 I
  have hp : I.PosDef:=Matrix.PosDef.one
  have eqF : F*Fᵀ=E := by
    have hh : Fᵀ=F := (CFC.sqrt_nonneg E).isSelfAdjoint.isHermitian.isSymm.eq
    rw [hh];exact CFC.sqrt_mul_sqrt_self _ hE.nonneg
  have dg : A*D*Aᵀ=G+E := by simpa only [eqF,one_smul] using noise_projection F G 1
  let T':=fromBlocks T (0:Matrix ι ι ℝ) 0 (v • I)
  have dt : A*T'*Aᵀ=T+v • E := by simpa only [eqF] using noise_projection F T v
  have hd : D.PosDef:=block_pd hG hp
  have hi := append_identity_injective F
  have hc:=cost_contrast hd (block_pd hT (hp.smul hv)) A hi hv
  change wishartCost v (A*D*Aᵀ) (A*T'*Aᵀ)≤wishartCost v D T' at hc
  rw [dg,dt] at hc
  have cce : wishartCost v D T'=wishartCost v G T := by rw [block_cost hG hT hp (hp.smul hv),cost_scale hp hv,divergence_self hp];ring
  refine ⟨hc.trans_eq cce,?_⟩
  intro x
  let y : Sum ι ι→ℝ:=Sum.elim x 0
  have ax : A*ᵥy=x := by
    change fromCols I F*ᵥSum.elim x (0:ι→ℝ)=_
    simp [fromCols_mulVec,I]
  have gg : IsUnit G:=hG.isUnit
  have ii : IsUnit I:=isUnit_one
  have inv : D⁻¹=fromBlocks G⁻¹ (0:Matrix ι ι ℝ) 0 I⁻¹ := by
    simp [D,inv_fromBlocks_zero₂₁_of_isUnit_iff G (0:Matrix ι ι ℝ) I (iff_of_true gg ii)]
  have ly : Gram.loss D⁻¹ y=Gram.loss G⁻¹ x := by
    rw [Gram.loss,inv]
    simp [y,fromBlocks_mulVec,dotProduct,Fintype.sum_sum_type,Gram.loss]
  have hl:=mahalanobis_contrast hd A hi y
  rwa [dg,ax,ly] at hl

omit [DecidableEq η] in
theorem orbit_add_covariance {G H B E : Matrix ι ι ℝ} (hG : G.PosDef) (hE : E.PosSemidef) {v z : ℝ}
    (hv : 0<v) (h : orbitAccept η G v z H B) : orbitAccept η (G+E) v z (H+v • E) B := by
  obtain ⟨T,Y,M,hT,hY,hM,hc⟩:=h
  obtain ⟨hcen,hl⟩:=add_noise_inequalities hG hT hE hv
  refine ⟨T+v • E,Y,M,hT.add_posSemidef (hE.smul hv.le),by rw [←add_assoc,hY],hM,?_⟩
  exact (add_le_add hcen (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun r _=>hl ((Y-M) r))) (by norm_num))).trans hc

omit [DecidableEq η] in
theorem orbit_scale_covariance {G H B : Matrix ι ι ℝ} (hG : G.PosDef) {c v s : ℝ} (hc : 0<c) (hv : 0<v)
    (h : orbitAccept η G v s H B) : orbitAccept η (c • G) v s (c • H) (c • B) := by
  let A:=√c • (1:Matrix ι ι ℝ)
  have ha (T : Matrix ι ι ℝ) : A*T*Aᵀ=c • T := by
    simp [A,smul_smul,←sq,sq_sqrt hc.le]
  have ha' : Function.Injective A.vecMul := by
    intro x y hh
    change x ᵥ* (√c • (1:Matrix ι ι ℝ))=y ᵥ* (√c • (1:Matrix ι ι ℝ)) at hh
    rw [vecMul_smul,vecMul_smul,vecMul_one,vecMul_one] at hh
    exact (smul_right_injective _ (sqrt_pos.mpr hc).ne') hh
  simpa only [ha] using orbit_contrast hG A ha' hv h

theorem common_add_covariance {G E : DiagnosticMatrix} (hG : G.PosDef) (hE : E.PosSemidef) {v : ℝ} (hv : 0<v)
    (i j : Fin 2) {H : DiagnosticMatrix} {b : ℝ} (h : (H,b)∈commonDiagnostics (Fin 2) v G (registry i) (registry j)) :
    (H+v • E,b)∈commonDiagnostics (Fin 2) v (G+E) (registry i) (registry j) := by
  obtain ⟨hp,hb,hN,hJ⟩:=h
  have hi:=(rank_accept (0:Fin 2) hG hp hv hb (registry i)).mpr hN
  let w:=freeLength v G H (registry j)
  have hj : registry j≠0 := by intro hf;have hh:=congrFun hf j;simp [registry] at hh
  have hw : 0≤w := le_max_left ..
  have hr : rankRate (Fin 2) v G (registry j) w H≤1 := (free_affine_support (0:Fin 2) hv hG hp hj).1.symm.le.trans hJ
  have ha:=(rank_accept (0:Fin 2) hG hp hv hw (registry j)).mpr hr
  have hg:=hG.add_posSemidef hE
  have hh:=hp.add_posSemidef (hE.smul hv.le)
  refine ⟨hh,hb,(rank_accept (0:Fin 2) hg hh hv hb (registry i)).mp (orbit_add_covariance hG hE hv hi),?_⟩
  apply csInf_le (s:={z : ℝ | ∃ b≥0, orbitAccept (Fin 2) (G+E) v z (H+v • E) (spike b (registry j))})
  · exact ⟨0,fun _ ⟨_,_,u⟩=>accepted_nonneg hv hg u⟩
  · exact ⟨w,hw,orbit_add_covariance hG hE hv ha⟩

theorem common_scale_covariance {G : DiagnosticMatrix} (hG : G.PosDef) {c v : ℝ} (hc : 0<c) (hv : 0<v)
    (i j : Fin 2) {H : DiagnosticMatrix} {b : ℝ} (h : (H,b)∈commonDiagnostics (Fin 2) v G (registry i) (registry j)) :
    (c • H,c*b)∈commonDiagnostics (Fin 2) v (c • G) (registry i) (registry j) := by
  obtain ⟨hp,hb,hN,hJ⟩:=h
  have trans {x : ℝ} (hx : 0≤x) (k : Fin 2) (hr : rankRate (Fin 2) v G (registry k) x H≤1) :
      orbitAccept (Fin 2) (c • G) v 1 (c • H) (spike (c*x) (registry k)) := by
    have o:=(rank_accept (0:Fin 2) hG hp hv hx (registry k)).mpr hr
    simpa only [spike,smul_smul] using orbit_scale_covariance hG hc hv o
  have hg:=hG.smul hc
  have hh:=hp.smul hc
  have hi := trans hb i hN
  let w:=freeLength v G H (registry j)
  have hj : registry j≠0 := by intro hf;have he:=congrFun hf j;simp [registry] at he
  have hw : 0≤w := le_max_left ..
  have hr : rankRate (Fin 2) v G (registry j) w H≤1 := (free_affine_support (0:Fin 2) hv hG hp hj).1.symm.le.trans hJ
  refine ⟨hh,mul_nonneg hc.le hb,(rank_accept (0:Fin 2) hg hh hv (mul_nonneg hc.le hb) (registry i)).mp hi,?_⟩
  apply csInf_le (s:={z : ℝ | ∃ b≥0, orbitAccept (Fin 2) (c • G) v z (c • H) (spike b (registry j))})
  · exact ⟨0,fun _ ⟨_,_,u⟩=>accepted_nonneg hv hg u⟩
  · exact ⟨c*w,mul_nonneg hc.le hw,trans hw j hr⟩

theorem contact_covariance_mono {G D : DiagnosticMatrix} (hG : G.PosDef) (hD : D.PosDef)
    (h : (D-G).PosSemidef) {v : ℝ} (hv : 0<v) (i j : Fin 2) (hij : i≠j) :
    squaredContact v G i j≤squaredContact v D i j := by
  have hh:=common_add_covariance hG h hv i j (point_spec hG hv i j hij)
  rw [show G+(D-G)=D by abel] at hh
  exact ((paper_contact_geometry hD hv i j hij).2.2.2 _ hh.2.1).2.mp ⟨_,hh.1,hh.2.2.1,hh.2.2.2⟩

theorem contact_covariance_scale {G : DiagnosticMatrix} (hG : G.PosDef) {c v : ℝ} (hc : 0<c) (hv : 0<v)
    (i j : Fin 2) (hij : i≠j) : squaredContact v (c • G) i j=c*squaredContact v G i j := by
  have low {D : DiagnosticMatrix} (hd : D.PosDef) {t : ℝ} (ht : 0<t) :
      t*squaredContact v D i j≤squaredContact v (t • D) i j := by
    have hh:=common_scale_covariance hd ht hv i j (point_spec hd hv i j hij)
    exact ((paper_contact_geometry (hd.smul ht) hv i j hij).2.2.2 _ hh.2.1).2.mp ⟨_,hh.1,hh.2.2.1,hh.2.2.2⟩
  apply le_antisymm _ (low hG hc)
  have h:=low (hG.smul hc) (inv_pos.mpr hc)
  rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul,←div_eq_inv_mul] at h
  exact (div_le_iff₀ hc).mp h |>.trans_eq (mul_comm ..)

theorem contact_covariance_sandwich {G D : DiagnosticMatrix} (hG : G.PosDef) (hD : D.PosDef) {ε v : ℝ}
    (hlo : (D-(1-ε) • G).PosSemidef) (hhi : ((1+ε) • G-D).PosSemidef) (he : 0≤ε) (he' : ε<1)
    (hv : 0<v) (i j : Fin 2) (hij : i≠j) :
    (1-ε)*squaredContact v G i j≤squaredContact v D i j ∧ squaredContact v D i j≤(1+ε)*squaredContact v G i j := by
  have h₀:=sub_pos.mpr he'
  have h₁:=add_pos_of_pos_of_nonneg zero_lt_one he
  have h:=contact_covariance_mono (hG.smul h₀) hD hlo hv i j hij
  have k:=contact_covariance_mono hD (hG.smul h₁) hhi hv i j hij
  rw [contact_covariance_scale hG h₀ hv i j hij] at h
  rw [contact_covariance_scale hG h₁ hv i j hij] at k
  exact ⟨h,k⟩

end
end ConfidenceBalls.Contact
