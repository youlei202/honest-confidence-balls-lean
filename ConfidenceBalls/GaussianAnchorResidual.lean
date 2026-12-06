module

public import ConfidenceBalls.GaussianAnchorOffset
public import ConfidenceBalls.GaussianGramNeighborhood

/-! The residual in a Gaussian anchor regression has a symmetric law;
its energy per row concentrates at the residual variance. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory TraceGaussian TraceExperiment
open scoped ENNReal Topology

noncomputable section

variable {ρ κ : Type*} [Fintype ρ] [Fintype κ] [DecidableEq κ]

def residualLaw (ρ : Type*) [Fintype ρ] (V : Matrix Unit Unit ℝ) : Measure (E ρ) :=
  (rows ρ V).map residualData

instance (V : Matrix Unit Unit ℝ) : IsProbabilityMeasure (residualLaw ρ V) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

theorem residual_symmetric {V : Matrix Unit Unit ℝ} (hV : V.PosSemidef) :
    MeasurePreserving (fun x : E ρ => -x) (residualLaw ρ V) (residualLaw ρ V) := by
  have hn := contrast_rows (ρ := ρ) hV (-(1 : Matrix Unit Unit ℝ))
  have he : (-(1 : Matrix Unit Unit ℝ))*V*(-(1 : Matrix Unit Unit ℝ))ᵀ=V := by simp
  rw [he] at hn
  have hx (x : ρ→Unit→ℝ) : residualData (color (-(1:Matrix Unit Unit ℝ)) x) = -residualData x := by
    ext r
    simp [residualData,color,Matrix.neg_mulVec]
  refine ⟨by fun_prop,?_⟩
  rw [residualLaw,Measure.map_map (by fun_prop) measurable_residualData]
  conv_rhs => rw [← hn.map_eq,Measure.map_map measurable_residualData hn.measurable]
  congr 1;funext x;exact (hx x).symm

theorem residual_energy [Nonempty ρ] (X : ρ→Unit→ℝ) :
    ‖residualData X‖^2=(Fintype.card ρ:ℝ)*empirical X () () := by
  have hd : (Fintype.card ρ:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑i,(X i ())^2)= (Fintype.card ρ:ℝ)*((Fintype.card ρ:ℝ)⁻¹*scatter X () ())
  rw [mul_inv_cancel_left₀ hd,scatter_entry]
  simp [pow_two]

theorem residual_lower_tail (d : ℕ → ℕ) [∀ n, NeZero (d n)] (hd : Tendsto (fun n => (d n:ℝ)) atTop atTop)
    {V : Matrix Unit Unit ℝ} (hV : V.PosSemidef) {a : ℝ} (ha : a<V () ()) :
    Tendsto (fun n => (residualLaw (Fin (d n)) V) {g | ‖g‖^2<(d n:ℝ)*a}) atTop (𝓝 0) := by
  let U := {H : Matrix Unit Unit ℝ | a<H () ()}
  have hU : U∈𝓝 V := (show Continuous (fun H : Matrix Unit Unit ℝ => H () ()) by fun_prop).continuousAt
    (lt_mem_nhds ha)
  have ht := gram_neighborhood d hd hV hU
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht (Eventually.of_forall fun _ => bot_le)
  apply Eventually.of_forall
  intro n
  rw [residualLaw,Measure.map_apply measurable_residualData (measurableSet_lt (by fun_prop) measurable_const)]
  apply measure_mono
  intro X hx h'
  change ‖residualData X‖^2<(d n:ℝ)*a at hx
  change a<empirical X () () at h'
  rw [residual_energy,Fintype.card_fin] at hx
  linarith [mul_le_mul_of_nonneg_left h'.le (Nat.cast_nonneg (d n):0≤(d n:ℝ))]

end
end ConfidenceBalls.MultiGaussian
