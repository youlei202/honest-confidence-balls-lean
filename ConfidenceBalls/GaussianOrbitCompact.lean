module

public import ConfidenceBalls.GaussianOrbitBounds

/-! Compactness of the nominal sublevel graph on bounded bias Grams.
The determinant inequality is closed even when the central factor
approaches the boundary of the positive semidefinite cone. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

abbrev PairFactor (ι : Type*) := Matrix (ι⊕ι) ι ℝ
abbrev NominalWitness (ι : Type*) := Matrix ι ι ℝ × PairFactor ι × PairFactor ι

def factorBox (b : ℝ) : Set (Matrix η ι ℝ) := univ.pi (fun _=>univ.pi (fun _=>Icc (-b) b))

omit [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η] in
theorem compact_factorBox (b : ℝ) : IsCompact (factorBox (ι := ι) (η := η) b) :=
  isCompact_univ_pi (fun _=>isCompact_univ_pi (fun _=>isCompact_Icc))

omit [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η] in
theorem in_factorBox (M : Matrix η ι ℝ) (b : ℝ) (h : ∀i j,|M i j|≤b) : M∈factorBox b :=
  fun i _ j _=>abs_le.mp (h i j)

def withinCost (τ : ℝ) (x : NominalWitness ι) :=
  x.1.PosDef ∧ wishartCost τ 1 x.1+Orbit.squaredDifference x.2.1 x.2.2/2≤1

theorem closed_withinCost {τ : ℝ} (hτ : 0<τ) : IsClosed {x : NominalWitness ι | withinCost τ x} := by
  let c (x : NominalWitness ι):=1-Orbit.squaredDifference x.2.1 x.2.2/2
  have hc : Continuous c:=by unfold c Orbit.squaredDifference;fun_prop
  have eqC : {x : NominalWitness ι | withinCost τ x}=
      {x | x.1.PosSemidef} ∩ {x | exp (detThreshold 1 id τ (c x) x.1 x.1)≤x.1.det} := by
    ext x
    have hz : (x.1-x.1).PosSemidef:=by rw [sub_self];exact Matrix.PosSemidef.zero
    have hp : penaltyFace 1 id x.1 x.1=0:=by simp [penaltyFace]
    have hh:=witness_iff 1 id hτ (c := c x) x.1 x.1
    simp only [hp,add_zero,hz,true_and] at hh
    change withinCost τ x ↔ x.1.PosSemidef ∧ exp (detThreshold 1 id τ (c x) x.1 x.1)≤x.1.det
    rw [← hh]
    exact and_congr_right (fun _=>by change _+_/2≤1 ↔ _≤1-_/2;constructor <;> intro h <;> linarith)
  rw [eqC]
  apply IsClosed.inter (isClosed_setOfPred_posSemidef.preimage continuous_fst)
  apply isClosed_le _ (by fun_prop)
  unfold detThreshold
  have hz (x : NominalWitness ι) : penaltyFace 1 id x.1 x.1=0:=by simp [penaltyFace]
  simp only [hz,mul_zero,add_zero]
  fun_prop

def nominalGraph (ι : Type*) [Fintype ι] [DecidableEq ι] (τ b : ℝ) : Set (Matrix ι ι ℝ × Matrix ι ι ℝ) :=
  {z | (∀i,z.1 i i≤b) ∧ diagnosticAccept τ 1 z.2 z.1}

theorem compact_nominalGraph {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) : IsCompact (nominalGraph ι τ b) := by
  let q:=Radial.upperRadius τ 0 1
  let C:=cube ι q ×ˢ (factorBox (ι := ι) (η := ι⊕ι) (b+3) ×ˢ factorBox (ι := ι) (η := ι⊕ι) (b+1))
  let F (x : NominalWitness ι):=(Studies.diagGram x.2.2,Studies.diagGram x.2.1+x.1)
  have hc : Continuous F:=by unfold F Studies.diagGram;fun_prop
  let D:={x : NominalWitness ι | ∀j,(F x).1 j j≤b}
  have hd : IsClosed D:=by
    have he : D=⋂j : ι,{x : NominalWitness ι | (F x).1 j j≤b}:=by ext x;simp [D]
    rw [he];apply isClosed_iInter;intro j
    apply isClosed_le _ continuous_const
    unfold F Studies.diagGram;fun_prop
  have hK : IsCompact (C∩({x : NominalWitness ι | withinCost τ x}∩D)) :=
    ((compact_cube _).prod ((compact_factorBox _).prod (compact_factorBox _))).inter_right ((closed_withinCost hτ).inter hd)
  have he : nominalGraph ι τ b=F '' (C∩({x : NominalWitness ι | withinCost τ x}∩D)) := by
    ext z
    constructor
    · rintro ⟨hbias,⟨T,Y,M,hT,hY,hM,hcost⟩⟩
      obtain ⟨ht,hy,hm,_⟩:=nominal_witness_bounds hτ hb hbias hT Y M hM hcost
      have ht' : T∈cube ι q := (cube_iff ..).mpr (fun i j=>(psd_abs T hT.posSemidef i j).trans (by linarith [ht i,ht j]))
      refine ⟨(T,Y,M),⟨⟨ht',in_factorBox Y _ hy,in_factorBox M _ hm⟩,⟨hT,hcost⟩,?_⟩,Prod.ext hM hY⟩
      intro j;change Studies.diagGram M j j≤b;rw [hM];exact hbias j
    · rintro ⟨⟨T,Y,M⟩,⟨_,⟨hT,hc'⟩,hd'⟩,rfl⟩
      exact ⟨hd',T,Y,M,hT,rfl,rfl,hc'⟩
  rw [he];exact hK.image hc

end
end ConfidenceBalls.MultiFace
