module

public import ConfidenceBalls.GaussianRegistryNestedLower

/-! The exact nested minimax profile on the full half-line, achieved for
both labels by the rule that attains the exact-sphere contact transition. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

def sphericalTarget (G : Full (Fin 2)) (d : ℕ→ℕ) (L b : ℕ→ℝ) (τ : ℝ) (i j : Fin 2) (W : ℝ) : Prop :=
  (∃B,Tendsto b atTop (𝓝 B) ∧ W=closedCurve G τ B i j) ∨
  (contactLayer d L b τ (squaredContact τ (MultiFace.diag G) i j) ∧ W=oneProgram G τ (squaredContact τ (MultiFace.diag G) i j) i) ∨
  (Tendsto b atTop atTop ∧ W=Revealed.pairBound G τ i)

/-- The upper guarantees for one ball on both sides of the moving contact.
The closed upper value holds for every convergent sequence of bias lengths. -/
def movingTarget (G : Full (Fin 2)) (d : ℕ→ℕ) (L b : ℕ→ℝ) (τ : ℝ) (i j : Fin 2) (W : ℝ) : Prop :=
  sphericalTarget G d L b τ i j W ∨
    (Tendsto b atTop (𝓝 (squaredContact τ (MultiFace.diag G) i j)) ∧
     Tendsto (fun n=>windowPosition (d n) (L n) (MultiFace.diag G) i j (b n)) atTop atBot ∧
     W=oneProgram G τ (squaredContact τ (MultiFace.diag G) i j) i)

theorem registry_nested_ball_sharp (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j) :
    ∃ K : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (E (Fin (d n))), (∀n,IsMarkovKernel (K n)) ∧
      (∀n,Experiment.valid (model G) Prod.fst (K n) (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-L n))) ∧
      ∀u : Bool, let a:=LabelSelection.selected u i j; let f:=LabelSelection.selected (!u) i j
        (∀ (b : ℕ→ℝ), (∀n,0≤b n) → ∀W : ℝ, movingTarget G d L b τ a f W →
          ∀ε>0, ∀ᶠ n in atTop, Experiment.valid (model G) Prod.fst (K n) (exactShell (d n) (L n) a (b n))
            (ENNReal.ofReal (√(L n*(W+ε)))) (SingleLower.ee (-L n))) ∧
        ∀ε>0, ∀ᶠ n in atTop, ∀B≥0,Experiment.valid (model G) Prod.fst (K n) (prefixShell (d n) (L n) a B)
          (ENNReal.ofReal (√(L n*(envelope G τ B a f+ε)))) (SingleLower.ee (-L n)) := by
  obtain ⟨K,hK,hcov,hw⟩:=common_registry_ball_sharp d L hτ hL hv hG i j hij
  refine ⟨K,hK,hcov,?_⟩
  intro u
  let a:=LabelSelection.selected u i j
  let f:=LabelSelection.selected (!u) i j
  have hfaces : twoFaces a f=twoFaces i j:=by cases u;rfl;exact Finset.pair_comm ..
  have hne : a≠f:=by cases u;exact hij;exact hij.symm
  have main (b : ℕ→ℝ) (hb : ∀n,0≤b n) (W : ℝ) (h : movingTarget G d L b τ a f W) :=
    hw u b hb W (by
      rcases h with (⟨B,hb',rfl⟩|⟨hl,he⟩|hfar)|⟨ht,hz,he⟩
      · have hB : 0≤B:=le_of_tendsto_of_tendsto' tendsto_const_nhds hb' hb
        have he:=two_value_formula (0:FactorIndex) hG hτ hB a f
        rw [hfaces] at he
        exact Or.inl ⟨B,hb',he.symm⟩
      · exact Or.inr (Or.inl ⟨Or.inl hl,he⟩)
      · exact Or.inr (Or.inr hfar)
      · exact Or.inr (Or.inl ⟨Or.inr ⟨ht,hz⟩,he⟩))
  refine ⟨main,?_⟩
  intro ε hε
  apply spheres_to_prefix d L hτ hL hv hG a f hne K _ hε
  intro b hb W h
  exact main b hb W (Or.inl (h.imp_right Or.inr))

theorem registry_nested_ball (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j) :
    ∃ K : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (E (Fin (d n))), (∀n,IsMarkovKernel (K n)) ∧
      (∀n,Experiment.valid (model G) Prod.fst (K n) (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-L n))) ∧
      ∀u : Bool, let a:=LabelSelection.selected u i j; let f:=LabelSelection.selected (!u) i j
        (∀ (b : ℕ→ℝ), (∀n,0≤b n) → ∀W : ℝ, sphericalTarget G d L b τ a f W →
          ∀ε>0, ∀ᶠ n in atTop, Experiment.valid (model G) Prod.fst (K n) (exactShell (d n) (L n) a (b n))
            (ENNReal.ofReal (√(L n*(W+ε)))) (SingleLower.ee (-L n))) ∧
        ∀ε>0, ∀ᶠ n in atTop, ∀B≥0,Experiment.valid (model G) Prod.fst (K n) (prefixShell (d n) (L n) a B)
          (ENNReal.ofReal (√(L n*(envelope G τ B a f+ε)))) (SingleLower.ee (-L n)) := by
  obtain ⟨K,hK,hcov,hw⟩:=registry_nested_ball_sharp d L hτ hL hv hG i j hij
  refine ⟨K,hK,hcov,?_⟩
  intro u
  exact ⟨fun b hb W h=>(hw u).1 b hb W (Or.inl h),(hw u).2⟩

theorem gaussian_nested_profile (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀B≥0,|prefixSquared (d n) (L n) G i j B-envelope G τ B i j|≤ε := by
  obtain ⟨K,hK,hcov,hw⟩:=registry_nested_ball d L hτ hL hv hG i j hij
  have upper (e : ℝ) (he : 0<e) : ∀ᶠ n in atTop,∀B≥0,prefixRadius (d n) (L n) G i j B≤ENNReal.ofReal (√(L n*(envelope G τ B i j+e))) :=
    ((hw false).2 e he).mono fun n hn B hb=>sInf_le ⟨K n,hK n,hcov n,hn B hb⟩
  have hf : ∀ᶠ n in atTop,∀B≥0,prefixRadius (d n) (L n) G i j B≠⊤:=(upper 1 zero_lt_one).mono fun n h B hb=>ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h B hb)
  filter_upwards [hL.eventually_gt_atTop 0,upper ε hε,uniform_prefix_lower d L hτ hL hv hG i j hij hf hε] with n hl hu hlow
  intro B hb
  have hW : 0≤envelope G τ B i j:=(closed_nonneg hG hτ le_rfl i j).trans (point_le_envelope hG hτ le_rfl hb i j)
  have he:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu B hb)
  rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at he
  have hs:=(sq_le_sq₀ ENNReal.toReal_nonneg (sqrt_nonneg _)).mpr he
  rw [sq_sqrt (mul_nonneg hl.le (add_nonneg hW hε.le))] at hs
  have hsq : prefixSquared (d n) (L n) G i j B≤envelope G τ B i j+ε:=(div_le_iff₀ hl).mpr (by rwa [mul_comm] at hs)
  rw [abs_le]
  constructor <;> linarith [hlow B hb]

end
end ConfidenceBalls.Contact
