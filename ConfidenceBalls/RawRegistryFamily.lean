module

public import ConfidenceBalls.RawRegistryBandStage

/-! Design-specific iid limits with coverage over the whole unknown
covariance family and a single rule for both possible labels. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

abbrev RegistryTarget := Full (Fin 2)→(ℕ→ℝ)→Fin 2→Fin 2→ℝ→Prop

def FamilyUpper (goal : RegistryTarget) (d n : ℕ→ℕ) (L : ℕ→ℝ) (τ : ℝ)
    (moment : (t : ℕ)→Measure (V (d t*3))→Prop) (family : (t : ℕ)→Set (StudyDesign (d t))) (i j : Fin 2) : Prop :=
  ∃ K : (t : ℕ)→Experiment.Rule (Fin (n t)→V (d t*3)) (V (d t)),(∀t,IsMarkovKernel (K t)) ∧
    (∀t,Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) (K t) {s | s.2.1∈coverage (twoFaces i j)} ⊤ (SingleLower.ee (-L t))) ∧
    ∀u : Bool, let a:=LabelSelection.selected u i j; let f:=LabelSelection.selected (!u) i j
      (∀(Γ : Full (Fin 2)),Γ.PosDef→∀(b : ℕ→ℝ),(∀t,0≤b t)→∀W : ℝ,goal Γ b a f W→
        ∀ε>0, ∀ᶠ t in atTop, ∀p : family t,block p.val=Γ→
          Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) (K t)
            {s | s.1=p ∧ s.2.1∈rawShell (d t) (n t:ℝ) (L t) a (b t)}
            (ENNReal.ofReal (√(L t*(W+ε)/(n t:ℝ)))) (SingleLower.ee (-L t))) ∧
      ∀ε>0, ∀ᶠ t in atTop, ∀B≥0,∀p : family t,
        Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) (K t)
          {s | s.1=p ∧ s.2.1∈rawPrefix (d t) (n t:ℝ) (L t) a B}
          (ENNReal.ofReal (√(L t*(envelope (diffCov (block p.val)) τ B a f+ε)/(n t:ℝ)))) (SingleLower.ee (-L t))

def FamilyProfile (goal : RegistryTarget) (d n : ℕ→ℕ) (L : ℕ→ℝ) (τ : ℝ)
    (moment : (t : ℕ)→Measure (V (d t*3))→Prop) (family : (t : ℕ)→Set (StudyDesign (d t))) (i j : Fin 2) : Prop :=
  ∀(Γ : Full (Fin 2)),Γ.PosDef→∀p : (t : ℕ)→family t,(∀t,block (p t).val=Γ)→
    (∀(b : ℕ→ℝ),(∀t,0≤b t)→∀W : ℝ,goal Γ b i j W→
      Tendsto (fun t=>iidSquared (n:=n t) (family t) (p t) (moment t) (L t) i j (rawShell (d t) (n t:ℝ) (L t) i (b t))) atTop (𝓝 W)) ∧
    ∀ε>0,∀ᶠ t in atTop,∀B≥0,|iidSquared (n:=n t) (family t) (p t) (moment t) (L t) i j (rawPrefix (d t) (n t:ℝ) (L t) i B)-envelope (diffCov Γ) τ B i j|≤ε

def FamilyResult (goal : RegistryTarget) (d n : ℕ→ℕ) (L : ℕ→ℝ) (τ : ℝ)
    (moment : (t : ℕ)→Measure (V (d t*3))→Prop) (family : (t : ℕ)→Set (StudyDesign (d t))) (i j : Fin 2) : Prop :=
  FamilyUpper goal d n L τ moment family i j ∧ FamilyProfile goal d n L τ moment family i j

theorem family_profile_of_upper (goal : RegistryTarget) (d n : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hn : ∀t,0<n t)
    (i j : Fin 2) (hij : i≠j) (moment : (t : ℕ)→Measure (V (d t*3))→Prop) (family : (t : ℕ)→Set (StudyDesign (d t)))
    (hGaussian : ∀t,moment t (stdGaussian (V (d t*3))))
    (ref : ∀Γ : Full (Fin 2),Γ.PosDef→∀b : ℕ→ℝ,(∀t,0≤b t)→∀W,goal Γ b i j W→
      Tendsto (fun t=>rawSquared (d t) (n t:ℝ) (L t) Γ i j (b t)) atTop (𝓝 W))
    (hu : FamilyUpper goal d n L τ moment family i j) : FamilyProfile goal d n L τ moment family i j := by
  obtain ⟨K,hK,hcov,hw⟩:=hu
  have hnested : NestedIidUpper d n L τ moment family i j:=⟨K,hK,hcov,fun u=>(hw u).2⟩
  intro Γ hΓ p hp
  refine ⟨?_,fun _ he=>unknown_nested_profile d n L hτ hL hv hn family p hΓ hp i j hij moment hGaussian hnested he⟩
  intro b hb W ht
  have hN t : 0<(n t:ℝ):=by exact_mod_cast hn t
  have hg:=ref Γ hΓ b hb W ht
  have hW : 0≤W:=le_of_tendsto_of_tendsto tendsto_const_nhds hg ((hL.eventually_gt_atTop 0).mono (fun t hl=>div_nonneg (mul_nonneg (hN t).le (sq_nonneg _)) hl.le))
  let S t:=rawShell (d t) (n t:ℝ) (L t) i (b t)
  let R t:=iidRadius (family t) (p t) (n t) (moment t) (coverage (twoFaces i j)) (S t) (SingleLower.ee (-L t))
  have cap (e : ℝ) (he : 0<e) : ∀ᶠ t in atTop,R t≤ENNReal.ofReal (√(L t*(W+e)/(n t:ℝ))) :=
    ((hw false).1 Γ hΓ b hb W ht e he).mono fun t hv'=>sInf_le ⟨K t,hK t,hcov t,hv' (p t) (hp t)⟩
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [hL.eventually_gt_atTop 0,cap 1 zero_lt_one,hg.eventually (lt_mem_nhds hc)] with t hl hf hq
    exact hq.trans_le (normalized_iid_lower (hn t) (family t) (p t) hΓ.posSemidef (hp t) (moment t) (hGaussian t) hl i j (S t)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf))
  · intro c hc
    let e:=(c-W)/2
    have he : 0<e:=by dsimp only [e];linarith
    filter_upwards [hL.eventually_gt_atTop 0,cap e he] with t hl hcap
    exact (normalized_cap (hN t) hl (add_nonneg hW he.le) hcap).trans_lt (by dsimp only [e];linarith)

end
end ConfidenceBalls.Raw.Registry
