module

public import ConfidenceBalls.ShiftedGaussianTests

/-! A finite-sample test bound under a changed Gaussian row covariance
and an arbitrary deterministic matrix of row means. The bounds depend
on the means only through quadratic forms of their difference. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

theorem add_means (G : Matrix ι ι ℝ) (M : Matrix ρ ι ℝ) :
    MeasurePreserving (fun X : ρ → ι → ℝ => fun j => M j+X j) (rows ρ G) (shiftedRows G M) := by
  let _ (r : ρ) : IsProbabilityMeasure (shiftedRow G (M r)) := inferInstance
  exact measurePreserving_pi (fun _ : ρ => row G) (fun j => shiftedRow G (M j))
    (fun j => ⟨by fun_prop,rfl⟩)

theorem score_swap (G T H : Matrix ι ι ℝ) : score G T H = -score T G H := by
  unfold score
  simp only [Matrix.sub_mul,Matrix.trace_sub]
  ring

def shiftEnergy (G : Matrix ι ι ℝ) (U : Matrix ρ ι ℝ) := ∑ j,Gram.loss G⁻¹ (U j)

def shiftVariance (G T : Matrix ι ι ℝ) (U : Matrix ρ ι ℝ) := ∑ j,Gram.loss T (G⁻¹ *ᵥ U j)

/-- Transfer for every randomized test valued in the unit interval. The
first term charges the covariance divergence and squared Mahalanobis
displacement. The remaining terms are ordinary concentration errors under
the reference law. -/
theorem shifted_test [Nonempty ρ] {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef)
    (M B : Matrix ρ ι ℝ) {ε : ℝ} (hε : 0<ε)
    (f : (ρ → ι → ℝ) → ℝ≥0∞) (hf : Measurable f) (h1 : ∀ x,f x≤1) :
    let d : ℝ := Fintype.card ρ
    let u := B-M
    let c := d*(divergence G T+(slope G T+1)*ε)+shiftEnergy G u/2
    (∫⁻x, f x ∂shiftedRows T B) ≤ ENNReal.ofReal (exp c)*(∫⁻x,f x ∂shiftedRows G M)+
      (ENNReal.ofReal (varianceSum T/(d*ε^2))+ENNReal.ofReal (shiftVariance G T u/(d*ε)^2)) := by
  let d : ℝ := Fintype.card ρ
  let U := B-M
  let W : Matrix ρ ι ℝ := fun j => G⁻¹ *ᵥ U j
  let c := d*(divergence G T+(slope G T+1)*ε)+shiftEnergy G U/2
  let s (X : ρ → ι → ℝ) := ∑ j,shiftedScore G T (M j) (B j) (X j)
  have hs : Measurable s := by unfold s;fun_prop
  have hd : 0<d := by dsimp [d];exact_mod_cast Fintype.card_pos
  apply (transfer_log_test (shiftedRows G M) (shiftedRows T B) s hs (sum_change hG hT M B) f hf h1 c).trans
  apply add_le_add_right
  let shift (Z : ρ → ι → ℝ) := fun j => B j+Z j
  let en : Set (ρ → ι → ℝ) := empirical ⁻¹' (box T ε)ᶜ
  let lin := {Z : ρ → ι → ℝ | d*ε≤|linearSum W Z|}
  have sub : shift ⁻¹' {x | c<s x} ⊆ en∪lin := by
    intro Z hZ
    by_contra hno
    have hnot := not_or.mp hno
    have hbox : empirical Z∈box T ε := by
      by_contra h
      exact hnot.1 h
    have hlin : |linearSum W Z|<d*ε := lt_of_not_ge hnot.2
    have hbound := (abs_le.mp (score_error (G := G) hT hbox)).1
    have hsc : score G T (empirical Z)≤divergence G T+slope G T*ε := by
      rw [score_swap];linarith
    have hh := mul_le_mul_of_nonneg_left hsc hd.le
    have hss : s (shift Z)=d*score G T (empirical Z)+shiftEnergy G U/2+linearSum W Z := by
      calc
        _ = d*score G T (empirical Z)+(∑ j,Gram.loss G⁻¹ (B j-M j))/2+
            ∑ j,Z j ⬝ᵥ G⁻¹ *ᵥ (B j-M j) := sum_decomposition (T := T) hG M B (Matrix.of Z)
        _ = _ := by
          simp only [linearSum,Finset.sum_apply]
          congr 1
          exact Finset.sum_congr rfl fun j _=>dotProduct_comm _ _
    change c<s (shift Z) at hZ
    rw [hss] at hZ
    dsimp only [c] at hZ
    nlinarith [(abs_lt.mp hlin).2]
  rw [← (add_means T B).map_eq,Measure.map_apply (by fun_prop) (measurableSet_lt measurable_const hs)]
  apply (measure_mono (μ := rows ρ T) sub).trans
  apply (measure_union_le _ _).trans
  apply add_le_add
  · rw [← ofReal_measureReal (measure_ne_top (rows ρ T) en)]
    exact ENNReal.ofReal_le_ofReal (box_failure (ρ := ρ) hT.posSemidef hε)
  · exact linear_tail hT.posSemidef W (mul_pos hd hε)

end
end ConfidenceBalls.MultiGaussian
