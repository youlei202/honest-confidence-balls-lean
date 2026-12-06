module

public import ConfidenceBalls.GaussianLinearLoss
public import ConfidenceBalls.GaussianRevealedLimit
public import ConfidenceBalls.GaussianFaceStudyBasis

/-! Identification of the variance at infinite bias with the inverse
generalized least-squares precision of the two reliable original studies. -/

@[expose] public section

namespace ConfidenceBalls.Revealed

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection MultiFace GaussianMeanReduction Contact

noncomputable section

private theorem injected {α β : Type*} [Fintype α] [DecidableEq β] (f : α→β) (hf : Function.Injective f)
    (w : α→ℝ) (i : α) : ((pick f)ᵀ*ᵥw) (f i)=w i := by
  classical
  simp [pick,Matrix.mulVec,dotProduct,hf.eq_iff]

private theorem outside {α β : Type*} [Fintype α] [DecidableEq β] (f : α→β) (w : α→ℝ) (j : β)
    (h : ∀k,f k≠j) : ((pick f)ᵀ*ᵥw) j=0 := by
  simp [pick,Matrix.mulVec,dotProduct,h]

private theorem excluded (i : Fin 2) (k : Option (freeFace i)) : incl (freeFace i) k≠some i := by
  cases k with
  | none=>simp [incl]
  | some k=>simpa only [incl,Option.map_some,ne_eq,Option.some.injEq] using (Finset.mem_erase.mp k.2).1

private def targetColumn : Option Unit→ℝ:=Pi.single none 1

private theorem constraint (i : Fin 2) (w : Option (Fin 2)→ℝ) :
    (insertion i)ᵀ*ᵥw=targetColumn ↔ w none=1 ∧ w (some i)=0 := by
  rw [insertion,Matrix.transpose_transpose]
  constructor
  · intro h
    exact ⟨by simpa only [pick_action,retained,targetColumn,Pi.single_eq_same] using congrFun h none,
      by simpa [pick_action,retained,targetColumn] using congrFun h (some ())⟩
  · rintro ⟨h0,hi⟩
    funext j;cases j <;> simp [pick_action,retained,targetColumn,h0,hi]

private theorem restricted_weights (i : Fin 2) (w : freeFace i→ℝ) :
    (insertion i)ᵀ*ᵥ((pick (incl (freeFace i)))ᵀ*ᵥweights w)=targetColumn := by
  apply (constraint i _).mpr
  exact ⟨injected (incl (freeFace i)) (incl_injective _) (weights w) none,outside _ _ _ (excluded i)⟩

private theorem represent_weights (i : Fin 2) (w : Option (Fin 2)→ℝ) (h : (insertion i)ᵀ*ᵥw=targetColumn) :
    ∃v : freeFace i→ℝ,(pick (incl (freeFace i)))ᵀ*ᵥweights v=w := by
  obtain ⟨h0,hi⟩:=(constraint i w).mp h
  let v (k : freeFace i):=w (some k.val)
  refine ⟨v,?_⟩
  funext k
  cases k with
  | none=>exact (injected (incl _) (incl_injective _) (weights v) none).trans h0.symm
  | some j=>
    by_cases hj : j=i
    · subst j;exact (outside _ _ _ (excluded i)).trans hi.symm
    · let j' : freeFace i:=⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
      exact injected (incl _) (incl_injective _) (weights v) (some j')

theorem revealed_schur {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) :
    residualCov G i none none=Fiber.value (MultiFace.diag (design G (freeFace i))) (pt (design G (freeFace i))) := by
  let A:=freeFace i
  let V:=design G A
  let P:=pick (incl A)
  let C:=residualCov G i
  have hV : V.PosDef:=hG.submatrix (incl_injective A)
  have hH : (MultiFace.diag V).PosDef:=hV.submatrix (Option.some_injective A)
  have hR : Gram.loss C targetColumn=C none none:=by simp [Gram.loss,targetColumn]
  have loss (w : A→ℝ) : Gram.loss G (Pᵀ*ᵥweights w)=Fiber.loss (MultiFace.diag V) (pt V) w:=by
    rw [fiber_loss hV.isHermitian.isSymm,loss_factor,Matrix.transpose_transpose,show P*G*Pᵀ=V from pick_cov _ _]
  obtain ⟨hl,he,hopt⟩:=optimal_contrast hG (subspace_precision hG i) targetColumn
  change Gram.loss G _=Gram.loss C targetColumn at he
  rw [hR] at he
  apply le_antisymm
  · let w:=Fiber.center (MultiFace.diag V) (pt V)
    have hh:=hopt (Pᵀ*ᵥweights w) (restricted_weights i w)
    change Gram.loss C targetColumn≤_ at hh
    rw [hR,loss] at hh
    exact hh.trans_eq (Fiber.attains hH _)
  · obtain ⟨w,hw⟩:=represent_weights i _ hl
    have hh:=Fiber.lower hH (pt V) w
    rw [← loss w,hw,he] at hh
    exact hh

theorem pair_gls {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i : Fin 2) (τ : ℝ) :
    pairBound (diffCov Γ) τ i=Radial.upperRadius τ 0 1*Gram.value (design Γ (freeFace i)) := by
  have hG : (diffCov Γ).PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  have hd : design (diffCov Γ) (freeFace i)=diffCov (design Γ (freeFace i)):=by
    simpa only [minus_one_shear] using design_sheared (-1) Γ (freeFace i)
  have hV : (design Γ (freeFace i)).PosDef:=hΓ.submatrix (incl_injective _)
  rw [pairBound,revealed_schur hG,hd,study_gls hV]

end
end ConfidenceBalls.Revealed
