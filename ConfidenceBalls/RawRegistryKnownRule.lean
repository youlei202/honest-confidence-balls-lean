module

public import ConfidenceBalls.RawRegistryCalibrated

/-! A single procedure on the original iid rows, for a known repeated
covariance and a specified row moment class. Performance is simultaneous
over the two labels, moving spheres and all nested classes. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def iidTarget (contact : Prop) (Γ : Full (Fin 2)) (d : ℕ→ℕ) (L b : ℕ→ℝ) (τ : ℝ) (i j : Fin 2) (W : ℝ) : Prop :=
  (∃B,Tendsto b atTop (𝓝 B) ∧ B≠threshold Γ τ i j ∧
    W=(if B<threshold Γ τ i j then closedCurve (diffCov Γ) τ B i j else oneProgram (diffCov Γ) τ B i)) ∨
  (contact ∧ contactLayer d L b τ (threshold Γ τ i j) ∧ W=oneProgram (diffCov Γ) τ (threshold Γ τ i j) i) ∨
  (Tendsto b atTop atTop ∧ W=Radial.upperRadius τ 0 1*Gram.value (design Γ (freeFace i)))

theorem iid_target_regime {contact : Prop} {Γ : Full (Fin 2)} {d : ℕ→ℕ} {L b : ℕ→ℝ} {τ W : ℝ} {i j : Fin 2} :
    iidTarget contact Γ d L b τ i j W → registryRegime Γ d L b τ i j W := by
  rintro (h|⟨_,h⟩|h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

def IidUpper (contact : Prop) (d n : ℕ→ℕ) (L : ℕ→ℝ) (τ : ℝ) (Γ : Full (Fin 2))
    (moment : (t : ℕ)→Measure (V (d t*3))→Prop) (family : (t : ℕ)→Set (StudyDesign (d t))) (i j : Fin 2) : Prop :=
  ∃ K : (t : ℕ)→Experiment.Rule (Fin (n t)→V (d t*3)) (V (d t)),(∀t,IsMarkovKernel (K t)) ∧
    (∀t,Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) (K t) {s | s.2.1∈coverage (twoFaces i j)} ⊤ (SingleLower.ee (-L t))) ∧
    ∀u : Bool, let a:=LabelSelection.selected u i j; let f:=LabelSelection.selected (!u) i j
      (∀ (b : ℕ→ℝ), (∀t,0≤b t) → ∀W : ℝ,iidTarget contact Γ d L b τ a f W →
        ∀ε>0, ∀ᶠ t in atTop, ∀p : family t,
          Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) (K t)
            {s | s.1=p ∧ s.2.1∈rawShell (d t) (n t:ℝ) (L t) a (b t)}
            (ENNReal.ofReal (√(L t*(W+ε)/(n t:ℝ)))) (SingleLower.ee (-L t))) ∧
      ∀ε>0, ∀ᶠ t in atTop, ∀B≥0,∀p : family t,
        Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) (K t)
          {s | s.1=p ∧ s.2.1∈rawPrefix (d t) (n t:ℝ) (L t) a B}
          (ENNReal.ofReal (√(L t*(envelope (diffCov Γ) τ B a f+ε)/(n t:ℝ)))) (SingleLower.ee (-L t))

theorem known_upper (contact : Prop) (d n : ℕ→ℕ) (L l η : ℕ→ℝ) {τ lo top : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hr : Tendsto (fun t=>l t/L t) atTop (𝓝 1)) (hlevel : contact→boundedLevel L l)
    (hn : ∀t,0<n t) {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j)
    (moment : (t : ℕ)→Measure (V (d t*3))→Prop) (family : (t : ℕ)→Set (StudyDesign (d t))) (p₀ : (t : ℕ)→family t)
    (hshape : ∀t,∀p : family t,BoundedStudy p.val lo top) (hsame : ∀t,∀p : family t,block p.val=Γ)
    (hSchedule : ∀ᶠ t in atTop,OriginalBands.{0,0} (d t) (n t) (moment t) lo top (η t) (L t) (l t)) :
    IidUpper contact d n L τ Γ moment family i j := by
  classical
  let G:=diffCov Γ
  have hG : G.PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  obtain ⟨K,hK,hcov,hw⟩:=calibrated_reference_ball d (fun t=>(n t:ℝ)) L l hτ hL hv hr (fun t=>by exact_mod_cast hn t) hΓ i j hij
  let A (t : ℕ):=coverage (σ:=Fin (d t)) (twoFaces i j)
  let valid (t : ℕ):=OriginalBands.{0,0} (d t) (n t) (moment t) lo top (η t) (L t) (l t)
  have out (t : ℕ) : ∃ k : Experiment.Rule (Fin (n t)→V (d t*3)) (V (d t)),IsMarkovKernel k ∧
      Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) k {s | s.2.1∈A t} ⊤ (SingleLower.ee (-L t)) ∧
      (valid t → ∀p : family t,∀(H : Set (State (Fin (d t)) (Fin 2))) (r : ℝ≥0∞),
        Experiment.valid (original ((n t:ℝ)⁻¹•Γ)) Prod.fst (K t) H r (SingleLower.ee (-l t)) →
        Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) k {s | s.1=p ∧ s.2.1∈H} r (SingleLower.ee (-L t))) := by
    by_cases ht : valid t
    · obtain ⟨k,hk,hA,hH⟩:=fixed_transfer (hn t) (moment t) ht (family t) (p₀ t) (hshape t) hΓ.posSemidef (hsame t) (A t) (K t) (hK t) (hcov t)
      exact ⟨k,hk,hA,fun _=>hH⟩
    · let k : Experiment.Rule (Fin (n t)→V (d t*3)) (V (d t)):=Kernel.deterministic (fun _=>(0,⊤)) measurable_const
      refine ⟨k,inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _)),?_,fun h=>(ht h).elim⟩
      intro s _
      change (Kernel.deterministic _ _ ∘ₘ Model (family t) (n t) (moment t) s) (Experiment.failure s.2.1.1 ⊤)≤_
      rw [Measure.deterministic_comp_eq_map,Measure.map_apply measurable_const (Experiment.measurable_failure _ _)]
      have hem : (fun _ : Fin (n t)→V (d t*3)=>(0,⊤)) ⁻¹' Experiment.failure s.2.1.1 ⊤=∅:=by ext x;simp [Experiment.failure]
      rw [hem,measure_empty];exact bot_le
  choose k hk hA hH using out
  refine ⟨k,hk,hA,?_⟩
  intro u
  let a:=LabelSelection.selected u i j
  let f:=LabelSelection.selected (!u) i j
  have hne : a≠f:=by cases u;exact hij;exact hij.symm
  constructor
  · intro b hb W hreg ε hε
    have hh : calibratedTarget G d L l b τ a f W:=by
      rcases hreg with ⟨B,hb',hoff,he⟩|⟨hc,hm,he⟩|⟨he,hW⟩
      · have hB : 0≤B:=le_of_tendsto_of_tendsto' tendsto_const_nhds hb' hb
        have h₁:=regular_value hG hτ hB a f hne hoff
        have h₂:=two_value_formula (0:FactorIndex) hG hτ hB a f
        exact Or.inl ⟨B,hb',he.trans (h₁.symm.trans h₂)⟩
      · exact Or.inr (Or.inl ⟨hlevel hc,hm,he⟩)
      · exact Or.inr (Or.inr ⟨he,hW.trans (Revealed.pair_gls hΓ a τ).symm⟩)
    filter_upwards [hSchedule,(hw u).1 b hb W hh ε hε] with t hs ht
    exact fun p=>hH t hs p _ _ ht
  · intro ε hε
    filter_upwards [hSchedule,(hw u).2 ε hε] with t hs ht
    exact fun B hB p=>hH t hs p _ _ (ht B hB)

end
end ConfidenceBalls.Raw.Registry
