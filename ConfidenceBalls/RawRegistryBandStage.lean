module

public import ConfidenceBalls.RawRegistryOrdinaryCompact

/-! A diagonal transfer of simultaneous Gaussian bands through an
estimated study covariance. All guarantees use one iid confidence ball. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

theorem transfer_stages (d n : ℕ→ℕ) (L l η : ℕ→ℝ) {lo top : ℝ} (moment : (t : ℕ)→Measure (V (d t*3))→Prop)
    (family : (t : ℕ)→Set (StudyDesign (d t))) (p₀ : (t : ℕ)→family t) (hshape : ∀t,∀p : family t,BoundedStudy p.val lo top)
    (i j : Fin 2) (I : Type) (H : (t m : ℕ)→family t→I→Set (State (Fin (d t)) (Fin 2))) (r : (t m : ℕ)→family t→I→ℝ≥0∞)
    (hcal : ∀ᶠ t in atTop,OriginalBands.{0,0} (d t) (n t) (moment t) lo top (η t) (L t) (l t))
    (hfit : ∀m,∀ᶠ t in atTop,GaussianBands (family t) (n t) meanVector Prod.fst (coverage (twoFaces i j)) (H t m) (r t m) (η t) (l t)) :
    ∃ (m : ℕ→ℕ) (K : (t : ℕ)→Experiment.Rule (Fin (n t)→V (d t*3)) (V (d t))),Tendsto m atTop atTop ∧ (∀t,IsMarkovKernel (K t)) ∧
      (∀t,Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) (K t) {s | s.2.1∈coverage (twoFaces i j)} ⊤ (SingleLower.ee (-L t))) ∧
      ∀ᶠ t in atTop,∀p : family t,∀g : I,Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) (K t)
        {s | s.1=p ∧ s.2.1∈H t (m t) p g} (r t (m t) p g) (SingleLower.ee (-L t)) := by
  classical
  let Q t m:=GaussianBands (family t) (n t) meanVector Prod.fst (coverage (twoFaces i j)) (H t m) (r t m) (η t) (l t)
  obtain ⟨m,hm,hgood⟩:=finite_stage Q hfit
  let active (t : ℕ):=Q t (m t) ∧ OriginalBands.{0,0} (d t) (n t) (moment t) lo top (η t) (L t) (l t)
  have out (t : ℕ) : ∃K : Experiment.Rule (Fin (n t)→V (d t*3)) (V (d t)),IsMarkovKernel K ∧
      Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) K {s | s.2.1∈coverage (twoFaces i j)} ⊤ (SingleLower.ee (-L t)) ∧
      (active t→∀p : family t,∀g : I,Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) K
        {s | s.1=p ∧ s.2.1∈H t (m t) p g} (r t (m t) p g) (SingleLower.ee (-L t))) := by
    by_cases hs : active t
    · obtain ⟨K,hK,hA,hH⟩:=hs.2 (family t) (p₀ t) (hshape t) _ I meanVector Prod.fst (coverage (twoFaces i j)) (H t (m t)) (r t (m t)) hs.1
      exact ⟨K,hK,hA,fun _=>hH⟩
    · let k : Experiment.Rule (Fin (n t)→V (d t*3)) (V (d t)):=Kernel.deterministic (fun _=>(0,⊤)) measurable_const
      refine ⟨k,inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _)),?_,fun h=>(hs h).elim⟩
      intro s _
      change (Kernel.deterministic _ _ ∘ₘ Model (family t) (n t) (moment t) s) (Experiment.failure s.2.1.1 ⊤)≤_
      rw [Measure.deterministic_comp_eq_map,Measure.map_apply measurable_const (Experiment.measurable_failure _ _)]
      have hem : (fun _ : Fin (n t)→V (d t*3)=>(0,⊤)) ⁻¹' Experiment.failure s.2.1.1 ⊤=∅:=by ext x;simp [Experiment.failure]
      rw [hem,measure_empty];exact bot_le
  choose K hK hA hH using out
  exact ⟨m,K,hm,hK,hA,(hgood.and hcal).mono fun t ht=>hH t ht⟩

abbrev LengthBand := Bool×Bool×{b : ℝ // 0≤b}

def ordinaryDomain {d : ℕ} (p : StudyDesign d) (N L τ s : ℝ) (i j : Fin 2) (g : LengthBand) :=
  let k:=LabelSelection.selected g.2.1 i j
  let f:=LabelSelection.selected (!g.2.1) i j
  if g.1 then rawPrefix d N L k g.2.2.val else
    (if s≤|g.2.2.val-threshold (block p) τ k f| then rawShell d N L k g.2.2.val else ∅)

def ordinaryCap {d : ℕ} (p : StudyDesign d) (N L τ ε : ℝ) (i j : Fin 2) (g : LengthBand) :=
  let k:=LabelSelection.selected g.2.1 i j
  let f:=LabelSelection.selected (!g.2.1) i j
  let W:=if g.1 then envelope (diffCov (block p)) τ g.2.2.val k f else closedCurve (diffCov (block p)) τ g.2.2.val k f
  ENNReal.ofReal (√(L*(W+ε)/N))

theorem ordinary_gaussian_bands {d n : ℕ} (family : Set (StudyDesign d)) (L l τ η s ε : ℝ) (i j : Fin 2)
    (h : ∀q : family,fittedOrdinary (n:=n) family q L l τ η s ε i j) :
    GaussianBands family n meanVector Prod.fst (coverage (twoFaces i j))
      (fun p=>ordinaryDomain p.val (n:ℝ) L τ s i j) (fun p=>ordinaryCap p.val (n:ℝ) L τ ε i j) η l := by
  intro q
  obtain ⟨K,hK,hA,hwidth⟩:=h q
  refine ⟨K,hK,hA,?_⟩
  intro p hrel g
  rcases g with ⟨v,u,b⟩
  cases v
  · let k:=LabelSelection.selected u i j
    let f:=LabelSelection.selected (!u) i j
    change Experiment.valid _ _ _ (if s≤|b.val-threshold (block p.val) τ k f| then rawShell d (n:ℝ) L k b.val else ∅)
      (ENNReal.ofReal (√(L*(closedCurve (diffCov (block p.val)) τ b.val k f+ε)/(n:ℝ)))) _
    split_ifs with hs
    · exact (hwidth p hrel u).2 b.val b.2 hs
    · exact fun _ h=>h.elim
  · exact (hwidth p hrel u).1 b.val b.2

end
end ConfidenceBalls.Raw.Registry
