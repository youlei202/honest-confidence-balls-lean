module

public import ConfidenceBalls.GaussianLabelPrecision

/-! **Theorem 2.** Raw three-study Gaussian observations with known
positive definite registry covariance. The free registry is indexed by
`i`; the reliable principal block uses the other registry and the anchor.
The common rule is a single sequence of Markov kernels for both labels. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

def closedCurve (G : Full (Fin 2)) (τ b : ℝ) (i j : Fin 2) :=
  max (oneProgram G τ b i) (mixedProgram G τ b i j)

def threshold (Γ : Full (Fin 2)) (τ : ℝ) (i j : Fin 2) :=
  squaredContact τ (MultiFace.diag (diffCov Γ)) i j

def registryRegime (Γ : Full (Fin 2)) (d : ℕ→ℕ) (L b : ℕ→ℝ) (τ : ℝ) (i j : Fin 2) (W : ℝ) : Prop :=
  (∃B : ℝ,Tendsto b atTop (𝓝 B) ∧ B≠threshold Γ τ i j ∧
    W=(if B<threshold Γ τ i j then closedCurve (diffCov Γ) τ B i j else oneProgram (diffCov Γ) τ B i)) ∨
  (contactLayer d L b τ (threshold Γ τ i j) ∧ W=oneProgram (diffCov Γ) τ (threshold Γ τ i j) i) ∨
  (Tendsto b atTop atTop ∧ W=Radial.upperRadius τ 0 1*Gram.value (design Γ (freeFace i)))

theorem regular_value {G : Full (Fin 2)} (hG : G.PosDef) {τ B : ℝ} (hτ : 0<τ) (hB : 0≤B)
    (i j : Fin 2) (hij : i≠j) (hoff : B≠squaredContact τ (MultiFace.diag G) i j) :
    labelValue FactorIndex G (twoFaces i j) (freeFace i) τ (spike B (registry i))=
      (if B<squaredContact τ (MultiFace.diag G) i j then closedCurve G τ B i j else oneProgram G τ B i) := by
  rcases hoff.lt_or_gt with lo|hi
  · rw [ite_eq_left lo];exact two_value_formula (0:FactorIndex) hG hτ hB i j
  · rw [ite_eq_right hi.not_gt,above_value (0:FactorIndex) hG hτ hB i j hij hi]
    exact congrArg sSup (one_values (0:FactorIndex) hG hτ hB i)

theorem registry_squared_limit (d : ℕ→ℕ) (N L b : ℕ→ℝ) {τ W : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j) (hn : ∀n,0≤b n)
    (h : registryRegime Γ d L b τ i j W) : Tendsto (fun n=>rawSquared (d n) (N n) (L n) Γ i j (b n)) atTop (𝓝 W) := by
  have hG : (diffCov Γ).PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  simp only [raw_squared _ (hN _) _ hΓ]
  rcases h with ⟨B,hb,hoff,rfl⟩|h
  · exact paper_label_off_contact d L b hτ hL hv hG i j hij hn hb hoff
  · apply contact_or_escape d L b hτ hL hv hG i j hij hn
    rcases h with h|⟨he,hW⟩
    · exact Or.inl h
    · exact Or.inr ⟨he,hW.trans (Revealed.pair_gls hΓ i τ).symm⟩

theorem registry_left {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) {τ : ℝ} (hτ : 0<τ) (i j : Fin 2) (hij : i≠j)
    (b : ℕ→ℝ) (hn : ∀n,0≤b n) (hb : Tendsto b atTop (𝓝 (threshold Γ τ i j))) (hleft : ∀ᶠ n in atTop,b n≤threshold Γ τ i j) :
    Tendsto (fun n=>closedCurve (diffCov Γ) τ (b n) i j) atTop (𝓝 (closedCurve (diffCov Γ) τ (threshold Γ τ i j) i j)) := by
  let G:=diffCov Γ
  have hG : G.PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  have hB : 0<threshold Γ τ i j:=(paper_contact_geometry (hG.submatrix (Option.some_injective (Fin 2))) hτ i j hij).1
  have hh:=closed_left_limit hG hτ hB (twoFaces i j) i b hb hleft
  simpa only [two_value_formula (0:FactorIndex) hG hτ (hn _) i j,two_value_formula (0:FactorIndex) hG hτ hB.le i j,closedCurve] using hh

theorem registry_original_ball (d : ℕ→ℕ) (N L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j) :
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (E (Fin (d n))), (∀n,IsMarkovKernel (k n)) ∧
      (∀n,Experiment.valid (original ((N n)⁻¹•Γ)) Prod.fst (k n) (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-L n))) ∧
      ∀u : Bool, ∀ (b : ℕ→ℝ), (∀n,0≤b n) → ∀W : ℝ,
        registryRegime Γ d L b τ (LabelSelection.selected u i j) (LabelSelection.selected (!u) i j) W →
        ∀ε>0, ∀ᶠ n in atTop, Experiment.valid (original ((N n)⁻¹•Γ)) Prod.fst (k n)
          (rawShell (d n) (N n) (L n) (LabelSelection.selected u i j) (b n))
          (ENNReal.ofReal (√(L n*(W+ε)/N n))) (SingleLower.ee (-L n)) := by
  let G:=diffCov Γ
  have hG : G.PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  obtain ⟨K,hK,hcov,hwidth⟩:=common_registry_ball d L hτ hL hv hG i j hij
  let c n:=√((N n)⁻¹)
  have hc n : 0<c n:=sqrt_pos.mpr (inv_pos.mpr (hN n))
  have hs n : (c n)^2=(N n)⁻¹:=sq_sqrt (inv_nonneg.mpr (hN n).le)
  refine ⟨fun n=>originalRule (scaledKernel (c n) (K n)),fun n=>by let _:=hK n;infer_instance,?_,?_⟩
  · intro n
    apply original_valid (hΓ.posSemidef.smul (inv_nonneg.mpr (hN n).le))
    rw [diff_precision Γ (hN n)]
    have hh:=scale_valid hG.posSemidef (hc n) (K n) (coverage (twoFaces i j)) ⊤ _ (by rintro s ⟨A,hA,hS⟩;exact ⟨A,hA,scale_nominal _ A s hS⟩) (hcov n)
    rwa [ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (hc n))] at hh
  · intro u b hb W hreg ε hε
    let a:=LabelSelection.selected u i j
    let f:=LabelSelection.selected (!u) i j
    have hne : a≠f:=by cases u;exact hij;exact hij.symm
    have hfaces : twoFaces a f=twoFaces i j:=by cases u;rfl;exact Finset.pair_comm ..
    have adapted :=hwidth u b hb W
    have hh : ∀ᶠ n in atTop,Experiment.valid (model G) Prod.fst (K n) (exactShell (d n) (L n) a (b n))
        (ENNReal.ofReal (√(L n*(W+ε)))) (SingleLower.ee (-L n)):=by
      apply adapted _ ε hε
      rcases hreg with ⟨B,hb',hoff,he⟩|h|⟨ht,he⟩
      · refine Or.inl ⟨B,hb',?_⟩
        have hB : 0≤B:=le_of_tendsto_of_tendsto' tendsto_const_nhds hb' hb
        have eq:=regular_value hG hτ hB a f hne hoff
        rw [hfaces] at eq
        exact he.trans eq.symm
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨ht,he.trans (Revealed.pair_gls hΓ a τ).symm⟩)
    filter_upwards [hh] with n hn
    apply original_valid (hΓ.posSemidef.smul (inv_nonneg.mpr (hN n).le))
    rw [diff_precision Γ (hN n)]
    have hu:=scale_label_valid hG.posSemidef (hc n) (K n) (freeFace a) (L n) (spike (b n) (registry a)) _ _ hn
    have he : c n*√(L n*(W+ε))=√(L n*(W+ε)/N n):=by rw [div_eq_inv_mul,sqrt_mul (inv_nonneg.mpr (hN n).le)]
    rw [← ENNReal.ofReal_mul (hc n).le,he] at hu
    change Experiment.valid (model ((c n)^2•G)) Prod.fst _ (nominal (freeFace a)∩Prod.snd ⁻¹' physicalOrbit _ _ ((N n)⁻¹•spike (b n) (registry a))) _ _
    rwa [← hs n]

/-- Sharp minimax two-registry limits, left boundary value and one common
honest ball on the original covariance scale. -/
theorem paper_cross (d : ℕ→ℕ) (N L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j) :
    (0<threshold Γ τ i j) ∧
    (∀ (b : ℕ→ℝ), (∀n,0≤b n) → ∀W : ℝ, registryRegime Γ d L b τ i j W →
      Tendsto (fun n=>rawSquared (d n) (N n) (L n) Γ i j (b n)) atTop (𝓝 W)) ∧
    (∀ (b : ℕ→ℝ), (∀n,0≤b n) → Tendsto b atTop (𝓝 (threshold Γ τ i j)) → (∀ᶠ n in atTop,b n≤threshold Γ τ i j) →
      Tendsto (fun n=>closedCurve (diffCov Γ) τ (b n) i j) atTop (𝓝 (closedCurve (diffCov Γ) τ (threshold Γ τ i j) i j))) ∧
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (E (Fin (d n))), (∀n,IsMarkovKernel (k n)) ∧
      (∀n,Experiment.valid (original ((N n)⁻¹•Γ)) Prod.fst (k n) (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-L n))) ∧
      ∀u : Bool, ∀ (b : ℕ→ℝ), (∀n,0≤b n) → ∀W : ℝ,
        registryRegime Γ d L b τ (LabelSelection.selected u i j) (LabelSelection.selected (!u) i j) W →
        ∀ε>0, ∀ᶠ n in atTop, Experiment.valid (original ((N n)⁻¹•Γ)) Prod.fst (k n)
          (rawShell (d n) (N n) (L n) (LabelSelection.selected u i j) (b n))
          (ENNReal.ofReal (√(L n*(W+ε)/N n))) (SingleLower.ee (-L n)) := by
  have hG : (diffCov Γ).PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  exact ⟨(paper_contact_geometry (hG.submatrix (Option.some_injective (Fin 2))) hτ i j hij).1,
    fun b hb _ h=>registry_squared_limit d N L b hτ hL hv hN hΓ i j hij hb h,
    fun b=>registry_left hΓ hτ i j hij b,registry_original_ball d N L hτ hL hv hN hΓ i j hij⟩

end
end ConfidenceBalls.Contact
