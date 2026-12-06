module

public import ConfidenceBalls.ContactPlateauValues
public import ConfidenceBalls.MultiGaussianFaceCompact

/-! Compactness and attainment for the worked two-registry mixture,
including variable diagnostics and prescribed bias shells. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set
open scoped Matrix Topology

noncomputable section

abbrev Candidate := M3×M3×ℝ

def candidates : Set Candidate :=
  {z | closedFace true z.1 ∧ closedFace false z.2.1 ∧ diagnostic z.1=diagnostic z.2.1 ∧ z.2.2∈Icc 0 1}

def objective (z : Candidate) := Fiber.value (diagnostic z.1) (z.2.2 • anchor z.1+(1-z.2.2) • anchor z.2.1)

def symOf (H : M2) : Diagnostic.Sym := ⟨H 0 0,H 0 1,H 1 1⟩

private theorem as_joint (f : Bool) (S : M3) :
    closedFace f S ↔ MultiGaussian.jointAccept ![0,label f] G 1 1 S := by
  have he (T : M3) (ht : T.PosDef) : faceCost (label f) S T=
      MultiGaussian.wishartCost 1 G T+((G.submatrix ![0,label f] ![0,label f])⁻¹*(S-T).submatrix ![0,label f] ![0,label f]).trace/2 := by
    rw [faceCost,MultiGaussian.wishartCost,clean_is_principal,clean_is_principal,log_div ht.det_pos.ne' designPositive.2.det_pos.ne']
    norm_num
  constructor <;> rintro ⟨T,ht,hr,hc⟩ <;> refine ⟨T,ht,hr,?_⟩
  · rwa [← he T ht]
  · rwa [he T ht]

private theorem diag_le_trace {S : M3} (h : S.PosDef) (i : Fin 3) : S i i≤S.trace :=
  Finset.single_le_sum (f := fun j=>S j j) (fun _ _=>h.posSemidef.diag_nonneg) (Finset.mem_univ i)

theorem compact_candidates : IsCompact candidates := by
  let branch (f : Bool) := {S : M3 | (∀i,S i i≤15) ∧ closedFace f S}
  have hb (f : Bool) : IsCompact (branch f) := by
    simpa only [branch,as_joint] using MultiGaussian.compact_joint G ![0,label f] zero_lt_one 1 15
  have hd : Continuous diagnostic := by unfold diagnostic Matrix.submatrix;fun_prop
  let same := {z : Candidate | diagnostic z.1=diagnostic z.2.1}
  have hh : IsClosed same := isClosed_eq (hd.comp continuous_fst) (hd.comp continuous_snd.fst)
  have he : candidates=(branch true ×ˢ (branch false ×ˢ Icc 0 1))∩same := by
    ext z
    constructor
    · rintro ⟨hs,hv,hsy,hp⟩
      have tr := commonTraceBounds hs hv hsy
      exact ⟨⟨⟨fun i=>(diag_le_trace (closedFacePositive hs) i).trans tr.1,hs⟩,
        ⟨fun i=>(diag_le_trace (closedFacePositive hv) i).trans tr.2,hv⟩,hp⟩,hsy⟩
    · rintro ⟨⟨⟨_,hs⟩,⟨_,hv⟩,hp⟩,hsy⟩
      exact ⟨hs,hv,hsy,hp⟩
  rw [he]
  exact ((hb true).prod ((hb false).prod isCompact_Icc)).inter_right hh

theorem continuous_objective : ContinuousOn objective candidates := by
  intro z hz
  have hd : (diagnostic z.1).PosDef := (closedFacePositive hz.1).submatrix (Fin.succ_injective 2)
  have hD : Continuous (fun w : Candidate => diagnostic w.1) := by unfold diagnostic Matrix.submatrix;fun_prop
  have hA : Continuous (fun w : Candidate => w.2.2 • anchor w.1+(1-w.2.2) • anchor w.2.1) := by unfold anchor;fun_prop
  have hi : ContinuousAt (fun w : Candidate => (diagnostic w.1)⁻¹) z := (continuousAt_matrix_inv (diagnostic z.1) (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hd.det_pos.ne')).comp (f := fun w : Candidate => diagnostic w.1) hD.continuousAt
  have hf : Continuous (fun w : M2×(Fin 2→ℝ) => Gram.loss w.1 w.2) := by unfold Gram.loss Matrix.mulVec dotProduct;fun_prop
  exact (hA.fst.continuousAt.sub (hf.continuousAt.comp (hi.prodMk hA.snd.continuousAt))).continuousWithinAt

def allowed (f : Bool) (H : M2) (B : ℝ) : Prop :=
  ∀ W : {W : Diagnostic.Sym // W.Pos},Diagnostic.plane W.val (symOf H) f B≤1

theorem symOf_matrix {H : M2} (hH : H.PosDef) : (symOf H).mat=H ∧ (symOf H).Pos := by
  obtain ⟨W,hw,rfl⟩ := Diagnostic.matrixCoversAll hH
  have he : symOf W.mat=W := by cases W;rfl
  rw [he]
  exact ⟨rfl,hw⟩

theorem allowed_iff (f : Bool) {H : M2} (hH : H.PosDef) {B : ℝ} (hb : 0≤B) :
    allowed f H B ↔ nominalCost H (Diagnostic.coord f) B≤1 := by
  obtain ⟨he,hpos⟩ := symOf_matrix hH
  rw [←he,←Diagnostic.nominalAgrees,he]
  constructor
  · intro h
    obtain ⟨W,hw,hv⟩ := Diagnostic.nominal_tangent hpos f hb
    exact hv ▸ h ⟨W,hw⟩
  · intro h W
    exact (Diagnostic.directionalSupport hpos W.property f hb).trans h

theorem allowed_closed {X : Type*} [TopologicalSpace X] {H : X→M2} {B : X→ℝ}
    (hH : Continuous H) (hB : Continuous B) (f : Bool) : IsClosed {z : X | allowed f (H z) (B z)} := by
  simp only [allowed,Set.ofPred_forall]
  apply isClosed_iInter
  intro W
  exact isClosed_le (by unfold Diagnostic.plane Diagnostic.pairing symOf;fun_prop) continuous_const

theorem mixed_image (a : M2→Prop) :
    mixedValues a=objective '' {z : Candidate | z∈candidates ∧ a (diagnostic z.1)} := by
  ext v
  constructor
  · rintro ⟨S,V,p,hs,hv,same,ha,hp,rfl⟩
    exact ⟨(S,V,p),⟨⟨hs,hv,same,hp⟩,ha⟩,rfl⟩
  · rintro ⟨⟨S,V,p⟩,⟨⟨hs,hv,same,hp⟩,ha⟩,rfl⟩
    exact ⟨S,V,p,hs,hv,same,ha,hp,rfl⟩

theorem compact_shell (f : Bool) {B : ℝ} (hB : 0≤B) :
    IsCompact (mixedValues (fun H=>nominalCost H (Diagnostic.coord f) B≤1)) := by
  rw [mixed_image]
  have he : {z : Candidate | z∈candidates ∧ nominalCost (diagnostic z.1) (Diagnostic.coord f) B≤1}=
      candidates∩{z : Candidate | allowed f (diagnostic z.1) B} := by
    ext z
    exact and_congr_right (fun hz=>(allowed_iff f ((closedFacePositive hz.1).submatrix (Fin.succ_injective 2)) hB).symm)
  rw [he]
  apply (compact_candidates.inter_right (allowed_closed _ continuous_const f)).image_of_continuousOn (continuous_objective.mono inter_subset_left)
  unfold diagnostic Matrix.submatrix;fun_prop

end
end ConfidenceBalls.Contact.Peak.Upper
