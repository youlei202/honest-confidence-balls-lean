module

public import ConfidenceBalls.MultiGaussianMarginal
public import ConfidenceBalls.Orbit

/-! Joint and true diagnostic confidence tests for arbitrary noncentral
Gaussian rows. In whitened diagnostic coordinates the latter is exactly
the two-factor program on twice as many rows as diagnostic columns. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι κ ν η σ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype η] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] [DecidableEq η] [DecidableEq σ]

omit [DecidableEq η] in
theorem white_energy (Y M : Matrix η κ ℝ) :
    (∑r, Gram.loss (1 : Matrix κ κ ℝ)⁻¹ ((Y-M) r))=Orbit.squaredDifference Y M := by
  simp only [inv_one,Gram.loss,Matrix.one_mulVec,dotProduct,Orbit.squaredDifference,
    Matrix.sub_apply,← sq]
  exact Finset.sum_comm

def diagnosticAccept (a c : ℝ) (H B : Matrix κ κ ℝ) : Prop :=
  ∃ (T : Matrix κ κ ℝ) (Y M : Matrix (κ⊕κ) κ ℝ), T.PosDef ∧
    Studies.diagGram Y+T=H ∧ Studies.diagGram M=B ∧
    wishartCost a 1 T+Orbit.squaredDifference Y M/2≤c

omit [DecidableEq η] in
theorem diagnostic_of_orbit {a c : ℝ} {S B : Matrix κ κ ℝ}
    (h : orbitAccept η (1 : Matrix κ κ ℝ) a c S B) : diagnosticAccept a c S B := by
  obtain ⟨T,Y,M,hT,hS,hB,hcost⟩:=h
  have hp := Studies.diagnostic_gram_psd (Orbit.combined Y M)
  obtain ⟨Y',M',he⟩:=Orbit.realizable_iff.mp hp
  change Orbit.joint Y' M'=Orbit.joint Y M at he
  have hd : Studies.diagGram Y'=Studies.diagGram Y := congrArg (fun Z=>Z.submatrix Sum.inl Sum.inl) he
  have hm : Studies.diagGram M'=Studies.diagGram M := congrArg (fun Z=>Z.submatrix Sum.inr Sum.inr) he
  have hc : Orbit.squaredDifference Y' M'=Orbit.squaredDifference Y M := by
    rw [← Orbit.penalty_eq,he,Orbit.penalty_eq]
  refine ⟨T,Y',M',hT,hd ▸ hS,hm ▸ hB,?_⟩
  rwa [hc,← white_energy]

def rejectDiagnostic (m : ℕ) (f : κ→ι) (g : ν→ι) (G : Matrix ι ι ℝ)
    (M : σ→ι→ℝ) (L Q : ℝ) : Set (σ→ι→ℝ) :=
  {X | ¬jointAccept f G ((m:ℝ)/L) Q (scaledGram L X) ∨
    ¬diagnosticAccept ((m:ℝ)/L) Q ((scaledGram L X).submatrix g g) ((scaledGram L M).submatrix g g)}

/-- Both actual costs have feasible witnesses on the same good observation
event. The diagnostic coordinates can include reliable or biased columns. -/
theorem joint_diagnostic_pivot {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (h₀ m : ℕ) (hk : Fintype.card ι≤h₀) (hd : Fintype.card σ=h₀+m) (hm : 0<m)
    (f : κ→ι) (hf : Function.Injective f) (g : ν→ι) (hg : Function.Injective g)
    (hw : G.submatrix g g=1) (M : σ→ι→ℝ) (hz : ∀r j,M r (f j)=0) {L : ℝ} (hL : 0<L) (Q : ℝ) :
    (observed G M).real (rejectDiagnostic m f g G M L Q) ≤
      (splitLaw (Fin m) (Fin h₀×ι) G).real (pivotOverflow (Fin m) (Fin h₀×ι) G L Q) := by
  apply le_trans _ (noncentral_pivot hG h₀ m hk hd f hf M hz hL Q)
  apply measureReal_mono _ (measure_ne_top (observed G M) _)
  intro X hx
  rcases hx with hx|hx
  · exact Or.inl hx
  · right
    intro ho
    have hc:=orbit_marginal hG g hg (div_pos (by exact_mod_cast hm) hL) ho
    rw [hw] at hc
    exact hx (diagnostic_of_orbit hc)

/-- A single asymptotic cutoff applies to every deterministic row mean
and to every admissible choice of reliable and diagnostic columns. -/
theorem joint_diagnostic_unit {G : Matrix ι ι ℝ} (hG : G.PosDef) (h₀ : ℕ) (hk : Fintype.card ι≤h₀)
    (m : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (ha : Tendsto (fun n=>(m n:ℝ)/L n) atTop (𝓝 τ)) :
    ∃ Q : ℕ→ℝ, Tendsto Q atTop (𝓝 1) ∧ (∀ n,1<Q n) ∧ ∀ᶠ n in atTop,
      ∀ {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
      (f : κ→ι), Function.Injective f → ∀ g : ν→ι, Function.Injective g → G.submatrix g g=1 →
      ∀ M : Fin (h₀+m n)→ι→ℝ, (∀r j,M r (f j)=0) →
      (observed G M).real (rejectDiagnostic (m n) f g G M (L n) (Q n))≤exp (-L n) := by
  obtain ⟨Q,hQ,hQ',hs⟩:=pivot_unit (Fin h₀×ι) hG m L hτ hL ha
  refine ⟨Q,hQ,hQ',?_⟩
  filter_upwards [hs,hL.eventually_gt_atTop 0,ha.eventually (lt_mem_nhds hτ)] with n hn hLn hr
  intro κ ν _ _ _ _ f hf g hg hw M hM
  have hm : 0<m n := by
    by_contra! hz
    have he : m n=0 := Nat.eq_zero_of_le_zero hz
    simp [he] at hr
  exact (joint_diagnostic_pivot hG h₀ (m n) hk (Fintype.card_fin _) hm f hf g hg hw M hM hLn (Q n)).trans hn

end
end ConfidenceBalls.MultiGaussian
