module

public import ConfidenceBalls.MultiWishartGeometry

/-! Under any fixed Gaussian row covariance, its empirical Gram belongs
to each prescribed neighborhood with probability tending to one. The
complement may be taken in outer measure. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gram_neighborhood (d : ℕ → ℕ) [∀ n, NeZero (d n)] (hd : Tendsto (fun n => (d n:ℝ)) atTop atTop)
    {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {U : Set (Matrix ι ι ℝ)} (hU : U∈𝓝 H) :
    Tendsto (fun n => (rows (Fin (d n)) H) (empirical ⁻¹' Uᶜ)) atTop (𝓝 0) := by
  let h : ι → ι → ℝ := H
  change U ∈ 𝓝 h at hU
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  have hb : box H ε ⊆ U := by
    intro V hV
    apply he
    exact (dist_pi_le_iff hε.le).mpr fun i => (dist_pi_le_iff hε.le).mpr (hV i)
  have ht : Tendsto (fun n => varianceSum H/((d n:ℝ)*ε^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hd.atTop_mul_const (by positivity : 0<ε^2))
  have hz := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  simp only [Function.comp_def,ENNReal.ofReal_zero] at hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz (Eventually.of_forall fun _ => bot_le)
  apply Eventually.of_forall
  intro n
  apply (measure_mono (preimage_mono (compl_subset_compl.mpr hb))).trans
  rw [← ofReal_measureReal (measure_ne_top (rows (Fin (d n)) H) _)]
  simpa only [Fintype.card_fin] using ENNReal.ofReal_le_ofReal (box_failure (ρ := Fin (d n)) hH hε)

end
end ConfidenceBalls.MultiGaussian
