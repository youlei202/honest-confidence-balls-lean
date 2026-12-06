module

public import ConfidenceBalls.RawRegistryPhysicalVote

/-! A fitted Gaussian rule combines the ordinary ball, a universally
honest second ball, and one voted candidate for each reliable face. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def shortest {X E : Type*} [MeasurableSpace X] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] (k h : Experiment.Rule X E) :=
  LabelSelection.rule k h h univ ∅

theorem shortest_markov {X E : Type*} [MeasurableSpace X] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (k h : Experiment.Rule X E) [IsMarkovKernel k] [IsMarkovKernel h] : IsMarkovKernel (shortest k h) :=
  LabelSelection.markov_rule _ _ _ MeasurableSet.univ MeasurableSet.empty

theorem shortest_risk {X E : Type*} [MeasurableSpace X] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure X) (θ : E) (k h : Experiment.Rule X E) [IsMarkovKernel k] [IsMarkovKernel h] (r : ℝ≥0∞) (u : Bool) :
    (shortest k h ∘ₘ μ) (Experiment.failure θ r)≤
      (k ∘ₘ μ) (Experiment.failure θ (if u then ⊤ else r))+(h ∘ₘ μ) (Experiment.failure θ (if u then r else ⊤)) := by
  have H:=LabelSelection.risk μ θ k h h MeasurableSet.univ MeasurableSet.empty false r u
  cases u <;> simpa only [shortest,LabelSelection.selected,Bool.false_eq_true,Bool.not_false,ite_false,ite_true,compl_univ,measure_empty,add_zero] using H

theorem member_face {d : ℕ} (i j : Fin 2) {s : State (Fin d) (Fin 2)} (h : s∈coverage (twoFaces i j)) :
    ∃u : Bool,s∈nominal (freeFace (LabelSelection.selected u i j)) := by
  obtain ⟨A,hA,hS⟩:=h
  rcases Finset.mem_insert.mp hA with rfl|h
  · exact ⟨false,hS⟩
  · exact ⟨true,Finset.mem_singleton.mp h ▸ hS⟩

theorem face_member {d : ℕ} (i j : Fin 2) (u : Bool) {s : State (Fin d) (Fin 2)}
    (h : s∈nominal (freeFace (LabelSelection.selected u i j))) : s∈coverage (twoFaces i j) := by
  cases u
  · exact ⟨_,Finset.mem_insert_self ..,h⟩
  · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),h⟩

theorem ordinary_nominal {d : ℕ} (p : StudyDesign d) (N L τ s : ℝ) (i j : Fin 2) (g : LengthBand) :
    ordinaryDomain p N L τ s i j g⊆nominal (freeFace (LabelSelection.selected g.2.1 i j)) := by
  rcases g with ⟨v,u,b⟩
  cases v
  · let k:=LabelSelection.selected u i j
    let f:=LabelSelection.selected (!u) i j
    change (if s≤|b.val-threshold (block p) τ k f| then rawShell d N L k b.val else ∅)⊆nominal (freeFace k)
    split_ifs
    · exact inter_subset_left
    · exact empty_subset _
  · rintro t ⟨a,_,hh⟩
    exact hh.1

abbrev NearBand := Bool×{b : ℝ // 0≤b}

def nearDomain {d : ℕ} (p : StudyDesign d) (N L τ D : ℝ) (i j : Fin 2) (g : NearBand) :=
  let k:=LabelSelection.selected g.1 i j
  let f:=LabelSelection.selected (!g.1) i j
  if |(d:ℝ)-τ*L|+L*|g.2.val-threshold (block p) τ k f|≤D then rawShell d N L k g.2.val else ∅

def nearCap {d : ℕ} (p : StudyDesign d) (N L τ ε : ℝ) (i j : Fin 2) (g : NearBand) :=
  ENNReal.ofReal (√(L*(oneProgram (diffCov (block p)) τ g.2.val (LabelSelection.selected g.1 i j)+ε)/N))

abbrev JointBand (I : Type) := LengthBand ⊕ NearBand ⊕ I

def jointDomain {d : ℕ} {I : Type} (p : StudyDesign d) (N L τ s D : ℝ) (i j : Fin 2) (H : I→Set (State (Fin d) (Fin 2))) : JointBand I→Set (State (Fin d) (Fin 2))
  | .inl g=>ordinaryDomain p N L τ s i j g
  | .inr (.inl g)=>nearDomain p N L τ D i j g
  | .inr (.inr g)=>H g

def jointCap {d : ℕ} {I : Type} (p : StudyDesign d) (N L τ ε : ℝ) (i j : Fin 2) (r : I→ℝ≥0∞) : JointBand I→ℝ≥0∞
  | .inl g=>ordinaryCap p N L τ ε i j g
  | .inr (.inl g)=>nearCap p N L τ ε i j g
  | .inr (.inr g)=>r g

theorem joint_fitted {d n : ℕ} (family : Set (StudyDesign d)) (L l τ η s ε D : ℝ) (i j : Fin 2) (I : Type)
    (H : family→I→Set (State (Fin d) (Fin 2))) (r : family→I→ℝ≥0∞) (hsub : ∀p g,H p g⊆coverage (twoFaces i j))
    (hbase : ∀q : family,fittedOrdinary (n:=n) family q L (adjusted l) τ η s ε i j)
    (horacle : ∀u : Bool,∀q : family,fittedOracle (n:=n) family q L (adjusted l) τ η ε (LabelSelection.selected u i j))
    (hvote : ∀u : Bool,∀q : family,fittedVote (n:=n) family q L (adjusted l) τ η D (LabelSelection.selected u i j) (LabelSelection.selected (!u) i j))
    (hextra : GaussianBands family n meanVector Prod.fst (coverage (twoFaces i j)) H r η (adjusted l)) :
    GaussianBands family n meanVector Prod.fst (coverage (twoFaces i j))
      (fun p=>jointDomain p.val (n:ℝ) L τ s D i j (H p)) (fun p=>jointCap p.val (n:ℝ) L τ ε i j (r p)) η l := by
  classical
  intro q
  let laws t:=physicalReference (meanVector t) q.val.factor.toContinuousLinearMap n
  let idx (u : Bool):=LabelSelection.selected u i j
  let δ:=SingleLower.ee (-adjusted l)
  obtain ⟨B,hB,hBC,hBW⟩:=ordinary_gaussian_bands family L _ τ η s ε i j hbase q
  obtain ⟨S,hS,hSC,hSW⟩:=hextra q
  choose C hC hCC hCW using fun u:Bool=>horacle u q
  choose V hV hF hT using fun u:Bool=>hvote u q
  let U:=shortest B S
  let _ : IsMarkovKernel U:=shortest_markov B S
  let k:=LabelSelection.rule U (C false) (C true) (V false) (V true)
  let _:=hC false;let _:=hC true
  have hk : IsMarkovKernel k:=LabelSelection.markov_rule _ _ _ (hV false) (hV true)
  have both (t : State (Fin d) (Fin 2)) (r : ℝ≥0∞) (u : Bool)
      (h₀ : (B ∘ₘ laws t) (Experiment.failure t.1 (if u then ⊤ else r))≤δ)
      (h₁ : (S ∘ₘ laws t) (Experiment.failure t.1 (if u then r else ⊤))≤δ) :
      (U ∘ₘ laws t) (Experiment.failure t.1 r)≤δ+δ := (shortest_risk (laws t) t.1 B S r u).trans (add_le_add h₀ h₁)
  have bank (t : State (Fin d) (Fin 2)) (w : ℝ≥0∞) (u trial : Bool) (hc : t∈nominal (freeFace (idx u)))
      (h₀ : (U ∘ₘ laws t) (Experiment.failure t.1 (if trial then ⊤ else w))≤δ+δ)
      (h₁ : (C u ∘ₘ laws t) (Experiment.failure t.1 (if trial then w else ⊤))≤δ)
      (hm : trial=true→laws t (V u)ᶜ≤δ) : (k ∘ₘ laws t) (Experiment.failure t.1 w)≤SingleLower.ee (-l) := by
    have hh:=LabelSelection.risk (laws t) t.1 U (C false) (C true) (hV false) (hV true) u w trial
    have hw:=hF (!u) t (by simpa only [Bool.not_not] using hc)
    have Hm : (if trial then laws t (V u)ᶜ else 0)≤δ:=by cases trial;exact bot_le;exact hm rfl
    have cash : δ+δ+δ+δ+δ≤SingleLower.ee (-l):=by
      dsimp only [δ];rw [adjusted_budget]
      unfold partBudget SingleLower.ee
      repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith [exp_pos (-l)])
    cases u <;> exact hh.trans ((add_le_add (add_le_add (add_le_add h₀ h₁) hw) Hm).trans cash)
  refine ⟨k,hk,?_,?_⟩
  · intro t h
    obtain ⟨u,hu⟩:=member_face i j h
    exact bank t ⊤ u false hu (both t ⊤ false (hBC t h) (hSC t h)) (hCC u t hu) (by simp)
  · intro p hrel g t ht
    rcases g with g|g|g
    · have hlabel:=ordinary_nominal p.val (n:ℝ) L τ s i j g ht
      have hcov:=face_member i j g.2.1 hlabel
      exact bank t _ g.2.1 false hlabel (both t _ false (hBW p hrel g t ht) (hSC t hcov)) (hCC _ t hlabel) (by simp)
    · let u:=g.1
      let b:=g.2.val
      change t∈(if |(d:ℝ)-τ*L|+L*|b-threshold (block p.val) τ (idx u) (idx (!u))|≤D then rawShell d (n:ℝ) L (idx u) b else ∅) at ht
      split_ifs at ht with hc
      · have hcov:=face_member i j u ht.1
        exact bank t _ u true ht.1 (both t ⊤ false (hBC t hcov) (hSC t hcov)) (hCW u p hrel b g.2.2 t ht) (fun _=>hT u p hrel b g.2.2 hc t ht)
      · exact ht.elim
    · have hcov:=hsub p g ht
      obtain ⟨u,hu⟩:=member_face i j hcov
      exact bank t _ u false hu (both t _ true (hBC t hcov) (hSW p hrel g t ht)) (hCC u t hu) (by simp)

end
end ConfidenceBalls.Raw.Registry
