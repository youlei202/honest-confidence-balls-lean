module

public import ConfidenceBalls.GaussianOrbitRule

/-! The finite-dimensional comparison is simultaneous over all physical
bias Grams with the same measurable confidence ball. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

omit [DecidableEq ι] [DecidableEq σ] [Fintype ι] in
theorem diag_mean_gram (L : ℝ) (b : σ→ι→ℝ) : diag (scaledGram L (mean (0:E σ) b))=scaledGram L b := by
  ext i j;simp [diag,scaledGram,scatter_entry,mean]

omit [DecidableEq σ] in
theorem finite_configuration_rule {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1)
    (m : ℕ) {τ L Q ε : ℝ} (hτ : 0<τ) (hL : 0<L) (hv : 0<(m:ℝ)/L) (hQ : 1<Q) (hε : 0<ε)
    (hcal : ∀ b : σ→ι→ℝ, (observed G (mean 0 b)).real (rejectDiagnostic m (anchorOnly ι) some G (mean 0 b) L Q)≤exp (-L)) :
    let p:=shrink τ ((m:ℝ)/L) Q
    ∃ k : Experiment.Rule (Data σ ι) (E σ), IsMarkovKernel k ∧
       Experiment.valid (model G) Prod.fst k Set.univ ⊤ (SingleLower.ee (-L)) ∧
       ∀B : Matrix ι ι ℝ, Experiment.valid (model G) Prod.fst k (Prod.snd ⁻¹' physicalOrbit σ L B)
         (ENNReal.ofReal (√(L*(configurationValue G τ B+ε)/p))) (SingleLower.ee (-L)) := by
  let v:=(m:ℝ)/L
  let p:=shrink τ v Q
  obtain ⟨hp,hvt,hpQ⟩:=shrink_spec hτ hv (zero_lt_one.trans hQ)
  have hp1 : p≤1 := (min_le_left (1/Q) (τ/v)).trans ((div_le_one (zero_lt_one.trans hQ)).mpr hQ.le)
  obtain ⟨w,R,hw,hR,_,hcover,hwidth⟩:=configuration_selector hG hτ hε
  let f:=orbitReport (σ := σ) G τ v p L w R
  have hm : Measurable f:=measurable_orbitReport G τ v p L w R hw hR
  let k:=Kernel.deterministic f hm
  let cap (B : Matrix ι ι ℝ):=ENNReal.ofReal (√(L*(configurationValue G τ B+ε)/p))
  have valid (B : Matrix ι ι ℝ) : Experiment.valid (model G) Prod.fst k (Prod.snd ⁻¹' physicalOrbit σ L B) (cap B) (SingleLower.ee (-L)) := by
    rintro ⟨θ,b⟩ hb
    change scaledGram L b=B at hb
    have hB : B.PosSemidef := by
      rw [← hb,scaledGram,scatter_matrix]
      exact (Studies.diagnostic_gram_psd (Matrix.of b)).smul (inv_nonneg.mpr hL.le)
    let P:=observed G (mean 0 b)
    let bad:=rejectDiagnostic m (anchorOnly ι) some G (mean 0 b) L Q
    have hs:=shifted_model G θ b
    change (Kernel.deterministic f hm ∘ₘ model G (θ,b)) (Experiment.failure θ (cap B))≤_
    rw [Measure.deterministic_comp_eq_map,← hs.map_eq,Measure.map_map hm hs.measurable,
      Measure.map_apply (hm.comp hs.measurable) (Experiment.measurable_failure _ _)]
    have hsub : (f ∘ shift θ) ⁻¹' Experiment.failure θ (cap B) ⊆ bad := by
      intro X hx
      by_contra hgood
      change ¬(¬jointAccept (anchorOnly ι) G v Q (scaledGram L X) ∨
        ¬diagnosticAccept v Q (diag (scaledGram L X)) (diag (scaledGram L (mean 0 b)))) at hgood
      rw [diag_mean_gram,hb] at hgood
      simp only [not_or,not_not] at hgood
      have hh:=good_configuration_report hG hwhite hτ hv hp hp1 hvt hpQ hL w R hcover hwidth θ X hB hgood.1 hgood.2
      exact hx.elim (not_lt.mpr hh.1) (not_lt.mpr hh.2)
    apply (measure_mono hsub).trans
    change P bad≤ENNReal.ofReal (exp (-L))
    rw [← ofReal_measureReal (measure_ne_top P bad)]
    exact ENNReal.ofReal_le_ofReal (hcal b)
  refine ⟨k,inferInstance,?_,valid⟩
  rintro ⟨θ,b⟩ _
  exact Experiment.valid_mono (valid (scaledGram L b)) Subset.rfl le_top (θ,b) rfl

end
end ConfidenceBalls.MultiFace
