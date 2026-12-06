module

public import ConfidenceBalls.GaussianLabelBounds

/-! Compactness of exact nominal diagnostics for arbitrary study covariance.
The determinant inequality is closed even when the central factor
approaches the boundary of the positive semidefinite cone. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]


abbrev LabelWitness (ι η : Type*) := Matrix ι ι ℝ × Matrix η ι ℝ × Matrix η ι ℝ

def labelCost (G : Matrix ι ι ℝ) (τ : ℝ) (x : LabelWitness ι η) :=
  x.1.PosDef ∧ wishartCost τ G x.1+(∑r,Gram.loss G⁻¹ ((x.2.1-x.2.2) r))/2≤1

omit [DecidableEq η] in
theorem closed_labelCost (G : Matrix ι ι ℝ) {τ : ℝ} (hτ : 0<τ) : IsClosed {x : LabelWitness ι η | labelCost G τ x} := by
  let c (x : LabelWitness ι η):=1-(∑r,Gram.loss G⁻¹ ((x.2.1-x.2.2) r))/2
  have hc : Continuous c:=by unfold c Gram.loss Matrix.mulVec dotProduct;fun_prop
  have eqC : {x : LabelWitness ι η | labelCost G τ x}=
      {x | x.1.PosSemidef} ∩ {x | exp (detThreshold G id τ (c x) x.1 x.1)≤x.1.det} := by
    ext x
    have hz : (x.1-x.1).PosSemidef:=by rw [sub_self];exact Matrix.PosSemidef.zero
    have hp : penaltyFace G id x.1 x.1=0:=by simp [penaltyFace]
    have hh:=witness_iff G id hτ (c := c x) x.1 x.1
    simp only [hp,add_zero,hz,true_and] at hh
    change labelCost G τ x ↔ x.1.PosSemidef ∧ exp (detThreshold G id τ (c x) x.1 x.1)≤x.1.det
    rw [← hh]
    exact and_congr_right (fun _=>by change _+_/2≤1 ↔ _≤1-_/2;constructor <;> intro h <;> linarith)
  rw [eqC]
  apply IsClosed.inter (isClosed_setOfPred_posSemidef.preimage continuous_fst)
  apply isClosed_le _ (by fun_prop)
  unfold detThreshold
  have hz (x : LabelWitness ι η) : penaltyFace G id x.1 x.1=0:=by simp [penaltyFace]
  simp only [hz,mul_zero,add_zero]
  fun_prop


def labelNominalGraph (η : Type*) [Fintype η] (G : Matrix ι ι ℝ) (τ b : ℝ) : Set (Matrix ι ι ℝ × Matrix ι ι ℝ) :=
  {z | (∀i,z.1 i i≤b) ∧ orbitAccept η G τ 1 z.2 z.1}

omit [DecidableEq η] in
theorem compact_labelNominalGraph {G : Matrix ι ι ℝ} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) :
    IsCompact (labelNominalGraph η G τ b) := by
  let q:=Radial.upperRadius τ 0 1*G.trace
  let C:=cube ι q ×ˢ (factorBox (ι := ι) (η := η) (b+2*G.trace+3) ×ˢ factorBox (ι := ι) (η := η) (b+1))
  let F (x : LabelWitness ι η):=(Studies.diagGram x.2.2,Studies.diagGram x.2.1+x.1)
  have hc : Continuous F:=by unfold F Studies.diagGram;fun_prop
  let D:={x : LabelWitness ι η | ∀j,(F x).1 j j≤b}
  have hd : IsClosed D:=by
    have he : D=⋂j : ι,{x : LabelWitness ι η | (F x).1 j j≤b}:=by ext x;simp [D]
    rw [he];apply isClosed_iInter;intro j
    apply isClosed_le _ continuous_const
    unfold F Studies.diagGram;fun_prop
  have hK : IsCompact (C∩({x : LabelWitness ι η | labelCost G τ x}∩D)) :=
    ((compact_cube _).prod ((compact_factorBox _).prod (compact_factorBox _))).inter_right ((closed_labelCost G hτ).inter hd)
  have he : labelNominalGraph η G τ b=F '' (C∩({x : LabelWitness ι η | labelCost G τ x}∩D)) := by
    ext z
    constructor
    · rintro ⟨hbias,⟨T,Y,M,hT,hY,hM,hcost⟩⟩
      obtain ⟨ht,hy,hm,_⟩:=label_witness_bounds hG hτ hb hbias hT Y M hM hcost
      have ht' : T∈cube ι q := (cube_iff ..).mpr (fun i j=>(psd_abs T hT.posSemidef i j).trans (by linarith [ht i,ht j]))
      refine ⟨(T,Y,M),⟨⟨ht',in_factorBox Y _ hy,in_factorBox M _ hm⟩,⟨hT,hcost⟩,?_⟩,Prod.ext hM hY⟩
      intro j;change (Mᵀ*M) j j≤b;rw [hM];exact hbias j
    · rintro ⟨⟨T,Y,M⟩,⟨_,⟨hT,hc'⟩,hd'⟩,rfl⟩
      exact ⟨hd',T,Y,M,hT,rfl,rfl,hc'⟩
  rw [he];exact hK.image hc

end
end ConfidenceBalls.MultiFace
