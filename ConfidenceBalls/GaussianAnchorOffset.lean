module

public import ConfidenceBalls.GaussianAnchorModel

/-! Any randomized procedure in the Gaussian anchor experiment induces a
single randomized offset for its diagnostics, with uniform small miss
and width errors on the original constrained mean families. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory TraceGaussian TraceExperiment
open scoped ENNReal Topology

noncomputable section

variable {κ ρ : Type*} [Fintype κ] [Fintype ρ] [DecidableEq κ]

def atAnchor (m : Matrix ρ (Unit ⊕ κ) ℝ) : Prop := ∀ r,m r (.inl ())=0

theorem anchor_offset [Nonempty ρ] {G : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ} (hG : G.PosSemidef)
    (A H : Set (Matrix ρ κ ℝ)) (hA : A.Nonempty) (hH : H⊆A) {r δ η : ℝ≥0∞} (hη : 0<η)
    (h : Experiment.feasible (fun s : E ρ × Matrix ρ κ ℝ => anchorLaw G s.1 s.2)
      Prod.fst (Prod.snd ⁻¹' A) (Prod.snd ⁻¹' H) r δ) :
    ∃ k : Experiment.Rule (Matrix ρ κ ℝ) (E ρ), IsMarkovKernel k ∧
      (∀ m : Matrix ρ (Unit ⊕ κ) ℝ, atAnchor m → Matrix.of (columns Sum.inr m)∈A →
        (∫⁻ X, failAt k ⊤ (anchorData X) ∂observed G m)≤2*δ+η) ∧
      (∀ b∈H, (∫⁻ Y : Matrix ρ κ ℝ,wideAt k r Y ∂observed (G.submatrix Sum.inr Sum.inr) b)≤2*δ+η) := by
  classical
  let _ : StandardBorelSpace (Matrix ρ κ ℝ) := inferInstanceAs (StandardBorelSpace (ρ → κ → ℝ))
  let ν := (observed (G.submatrix Sum.inl Sum.inl) (0 : ρ→Unit→ℝ)).map residualData
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))
  have hh : Experiment.feasible (fun s : E ρ × Matrix ρ κ ℝ =>
      (anchorLaw G 0 s.2).map (shifted s.1)) Prod.fst (Prod.snd ⁻¹' A) (Prod.snd ⁻¹' H) r δ := by
    simpa only [anchor_translate] using h
  obtain ⟨u,hu⟩ := exists_ne (0:E ρ)
  obtain ⟨k,hk,hc,hw⟩ := reliability_offset u hu volume ν (anchorLaw G 0) (anchor_marginal hG) A H hA hH hη hh
  let _ := hk
  refine ⟨k,hk,?_,?_⟩
  · intro m hm ha
    let b := Matrix.of (columns Sum.inr m)
    have he : anchorMean (0:E ρ) b=m := by
      funext r j
      cases j with
      | inl a => cases a;exact (hm r).symm
      | inr i => rfl
    have hc' := hc b ha
    rw [anchorLaw,he,lintegral_map (measurable_failAt k _) measurable_anchorData] at hc'
    exact hc'
  · intro b hb
    rw [← diagnostic_marginal hG b]
    exact hw b hb

end
end ConfidenceBalls.MultiGaussian
