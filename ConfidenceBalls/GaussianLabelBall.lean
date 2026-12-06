module

public import ConfidenceBalls.ContactWindowVote
public import ConfidenceBalls.GaussianLabelCandidate

/-! A single randomized ball compares both revealed-label candidates with
the joint-face report. It is honest throughout the union of faces and
simultaneously attains all three bias regimes including contact. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

def contactLayer (d : ℕ→ℕ) (L b : ℕ→ℝ) (τ B : ℝ) : Prop :=
  ∃D : ℝ,∀ᶠ n in atTop, |(d n:ℝ)-τ*L n|+L n*|b n-B|≤D

theorem layer_tendsto {d : ℕ→ℕ} {L b : ℕ→ℝ} {τ B : ℝ} (hL : Tendsto L atTop atTop)
    (h : contactLayer d L b τ B) : Tendsto b atTop (𝓝 B) := by
  obtain ⟨D,hD⟩:=h
  have hc : Tendsto (fun n=>D/L n) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hL
  apply Metric.tendsto_nhds.mpr;intro ε hε
  filter_upwards [hD,hL.eventually_gt_atTop 0,hc.eventually (gt_mem_nhds hε)] with n hn hl hh
  rw [Real.dist_eq]
  exact ((le_div_iff₀ hl).mpr (by linarith [abs_nonneg ((d n:ℝ)-τ*L n)])).trans_lt hh

private theorem bank_budget (L : ℝ) : partBudget L+partBudget L+(partBudget L+partBudget L+partBudget L)+partBudget L≤SingleLower.ee (-L) := by
  unfold partBudget SingleLower.ee
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal;linarith [exp_pos (-L)]

theorem common_registry_ball_sharp (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2) (hij : i≠j) :
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (E (Fin (d n))), (∀n,IsMarkovKernel (k n)) ∧
      (∀n,Experiment.valid (model G) Prod.fst (k n) (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-L n))) ∧
      ∀u : Bool, let a:=LabelSelection.selected u i j; let f:=LabelSelection.selected (!u) i j
        ∀ (b : ℕ→ℝ), (∀n,0≤b n) → ∀W : ℝ,
          ((∃B : ℝ,Tendsto b atTop (𝓝 B) ∧ W=labelValue FactorIndex G (twoFaces i j) (freeFace a) τ (spike B (registry a))) ∨
            ((contactLayer d L b τ (squaredContact τ (MultiFace.diag G) a f) ∨ (Tendsto b atTop (𝓝 (squaredContact τ (MultiFace.diag G) a f)) ∧ Tendsto (fun n=>windowPosition (d n) (L n) (MultiFace.diag G) a f (b n)) atTop atBot)) ∧ W=oneProgram G τ (squaredContact τ (MultiFace.diag G) a f) a) ∨
            (Tendsto b atTop atTop ∧ W=Revealed.pairBound G τ a)) →
          ∀ε>0, ∀ᶠ n in atTop, Experiment.valid (model G) Prod.fst (k n) (exactShell (d n) (L n) a (b n))
            (ENNReal.ofReal (√(L n*(W+ε)))) (SingleLower.ee (-L n)) := by
  classical
  let idx (u : Bool):=LabelSelection.selected u i j
  have symm (u : Bool) : idx u≠idx (!u):=by cases u;exact hij;exact hij.symm
  let F:=twoFaces i j
  have hin (u : Bool) : freeFace (idx u)∈F:=by cases u;exact Finset.mem_insert_self ..;exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨base,hbase,hcover,hwidth⟩:=low_budget_ball d L hτ hL hv hG F
  choose C hC hknown horacle using fun u:Bool=>candidate_ball d L hτ hL hv hG (idx u)
  choose U hU hbad hnear hfar using fun u:Bool=>combined_vote d L hτ hL hv hG (idx u) (idx (!u)) (symm u)
  choose X hX hXbad hminus using fun u:Bool=>window_vote d L hτ (by norm_num : (0:ℝ)<1/8) hL hv hG (idx u) (idx (!u)) (symm u)
  let V (u : Bool) n:=U u n∪X u n
  have hV u n : MeasurableSet (V u n):=(hU u n).union (hX u n)
  have hwrong (u : Bool) n (t : State (Fin (d n)) (Fin 2)) (ht : t∈nominal (freeFace (idx (!u)))) :
      model G t (V u n)≤partBudget (L n)+partBudget (L n)+partBudget (L n):=
    (measure_union_le _ _).trans (add_le_add (hbad u n t ht) (hXbad u n t ht))
  let K n:=LabelSelection.rule (base n) (C false n) (C true n) (V false n) (V true n)
  have hk n : IsMarkovKernel (K n):=by let _:=hbase n;let _:=hC false n;let _:=hC true n;exact LabelSelection.markov_rule _ _ _ (hV false n) (hV true n)
  have bank (n : ℕ) (u : Bool) (t : State (Fin (d n)) (Fin 2)) (r : ℝ≥0∞) (trial : Bool)
      (ht : t∈nominal (freeFace (idx u)))
      (h₀ : (base n ∘ₘ model G t) (Experiment.failure t.1 (if trial then ⊤ else r))≤partBudget (L n))
      (h₁ : (C u n ∘ₘ model G t) (Experiment.failure t.1 (if trial then r else ⊤))≤partBudget (L n))
      (hm : trial=true→model G t (V u n)ᶜ≤partBudget (L n)) :
      (K n ∘ₘ model G t) (Experiment.failure t.1 r)≤SingleLower.ee (-L n) := by
    let _:=hbase n;let _:=hC false n;let _:=hC true n
    have hh:=LabelSelection.risk (model G t) t.1 (base n) (C false n) (C true n) (hV false n) (hV true n) u r trial
    have hw:=hwrong (!u) n t (by simpa only [Bool.not_not] using ht)
    have ht' : (if trial then model G t (V u n)ᶜ else 0)≤partBudget (L n):=by cases trial;exact bot_le;exact hm rfl
    cases u <;> exact hh.trans ((add_le_add (add_le_add (add_le_add h₀ h₁) hw) ht').trans (bank_budget _))
  refine ⟨K,hk,?_,?_⟩
  · intro n t ht
    obtain ⟨A,hA,hM⟩:=ht
    have hu : ∃u : Bool,t∈nominal (freeFace (idx u)):=by
      rcases Finset.mem_insert.mp hA with he|he
      · exact ⟨false,he ▸ hM⟩
      · exact ⟨true,(Finset.mem_singleton.mp he) ▸ hM⟩
    obtain ⟨u,hu⟩:=hu
    exact bank n u t ⊤ false hu (hcover n t ⟨A,hA,hM⟩) (hknown u n t hu) (by simp)
  · intro u
    dsimp only
    intro b hb W hW ε hε
    rcases hW with ⟨B,hb',rfl⟩|hW
    · have hscale : Tendsto (fun n=>spike (b n) (registry (idx u))) atTop (𝓝 (spike B (registry (idx u)))):=hb'.smul_const _
      filter_upwards [hwidth (freeFace (idx u)) (hin u) _ _ hscale ε hε] with n hn
      intro t ht;exact bank n u t _ false ht.1 (hn t ht) (hknown u n t ht.1) (by simp)
    · have sel : ((∃B : ℝ,Tendsto b atTop (𝓝 B) ∧ W=oneProgram G τ B (idx u)) ∨ W=Revealed.pairBound G τ (idx u)) ∧
          ∀ᶠ n in atTop, ∀t∈exactShell (d n) (L n) (idx u) (b n),model G t (V u n)ᶜ≤partBudget (L n) := by
        rcases hW with ⟨hc,he⟩|⟨hc,he⟩
        · rcases hc with hbounded|⟨ht,hz⟩
          · refine ⟨Or.inl ⟨_,layer_tendsto hL hbounded,he⟩,?_⟩
            obtain ⟨D,hD⟩:=hbounded
            filter_upwards [hnear u D,hD] with n hn hd
            intro t ht
            exact (measure_mono (compl_subset_compl.mpr (subset_union_left (t:=X u n)))).trans (hn _ hd t ht)
          · refine ⟨Or.inl ⟨_,ht,he⟩,?_⟩
            filter_upwards [hminus u b hb hz] with n hn
            intro t hm
            exact (measure_mono (compl_subset_compl.mpr (subset_union_right (s:=U u n)))).trans (hn t hm)
        · refine ⟨Or.inr he,?_⟩
          filter_upwards [hfar u b hb hc] with n hn
          intro t hm
          exact (measure_mono (compl_subset_compl.mpr (subset_union_left (t:=X u n)))).trans (hn t hm)
      filter_upwards [horacle u b hb W sel.1 ε hε,sel.2] with n hn hmiss
      intro t ht
      exact bank n u t _ true ht.1 (hcover n t ⟨_,hin u,ht.1⟩) (hn t ht) (fun _=>hmiss t ht)

theorem common_registry_ball (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2) (hij : i≠j) :
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (E (Fin (d n))), (∀n,IsMarkovKernel (k n)) ∧
      (∀n,Experiment.valid (model G) Prod.fst (k n) (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-L n))) ∧
      ∀u : Bool, let a:=LabelSelection.selected u i j; let f:=LabelSelection.selected (!u) i j
        ∀ (b : ℕ→ℝ), (∀n,0≤b n) → ∀W : ℝ,
          ((∃B : ℝ,Tendsto b atTop (𝓝 B) ∧ W=labelValue FactorIndex G (twoFaces i j) (freeFace a) τ (spike B (registry a))) ∨
            (contactLayer d L b τ (squaredContact τ (MultiFace.diag G) a f) ∧ W=oneProgram G τ (squaredContact τ (MultiFace.diag G) a f) a) ∨
            (Tendsto b atTop atTop ∧ W=Revealed.pairBound G τ a)) →
          ∀ε>0, ∀ᶠ n in atTop, Experiment.valid (model G) Prod.fst (k n) (exactShell (d n) (L n) a (b n))
            (ENNReal.ofReal (√(L n*(W+ε)))) (SingleLower.ee (-L n)) := by
  obtain ⟨K,hK,hcov,hw⟩:=common_registry_ball_sharp d L hτ hL hv hG i j hij
  refine ⟨K,hK,hcov,?_⟩
  intro u
  dsimp only
  intro b hb W h
  apply hw u b hb W
  rcases h with h|⟨ht,hv'⟩|h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨Or.inl ht,hv'⟩)
  · exact Or.inr (Or.inr h)

end
end ConfidenceBalls.Contact
