module

public import ConfidenceBalls.ShiftedGaussianPower
public import ConfidenceBalls.MultiGaussianRows
public import ConfidenceBalls.TraceQuantileAddition

/-! A Gaussian distribution with a larger covariance is an exact mixture
over deterministic matrices of means with the smaller row covariance. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory TraceGaussian
open scoped ENNReal

noncomputable section

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq ι] [DecidableEq κ]

private theorem lift_row (G : Matrix ι ι ℝ) :
    MeasurePreserving (WithLp.toLp 2) (row G) (multivariateGaussian 0 G) := by
  refine ⟨by fun_prop,?_⟩
  rw [row,Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

theorem row_add {G T : Matrix ι ι ℝ} (hG : G.PosSemidef) (hT : T.PosSemidef) :
    MeasurePreserving (fun z : (ι → ℝ) × (ι → ℝ) => z.1+z.2)
      ((row G).prod (row T)) (row (G+T)) := by
  have ha : MeasurePreserving (fun z : E ι × E ι => z.1+z.2)
      ((multivariateGaussian 0 G).prod (multivariateGaussian 0 T)) (multivariateGaussian 0 (G+T)) :=
    ⟨by fun_prop,TraceQuantile.center_add_law hG hT⟩
  have hb : MeasurePreserving WithLp.ofLp (multivariateGaussian 0 (G+T)) (row (G+T)) := ⟨by fun_prop,rfl⟩
  exact (hb.comp ha).comp ((lift_row G).prod (lift_row T))

theorem row_mixture (Y : Matrix κ ι ℝ) {T : Matrix ι ι ℝ} (hT : T.PosSemidef) :
    MeasurePreserving (fun z : (κ → ℝ) × (ι → ℝ) => Yᵀ *ᵥ z.1 + z.2)
      ((row (1:Matrix κ κ ℝ)).prod (row T)) (row (Yᵀ*Y+T)) := by
  have hY : (Yᵀ*Y).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self Y
  have h := white_image Yᵀ
  rw [← row_white,transpose_transpose] at h
  exact (row_add hY hT).comp (h.prod (MeasurePreserving.id _))

theorem rows_mixture (Y : Matrix κ ι ℝ) {T : Matrix ι ι ℝ} (hT : T.PosSemidef) :
    MeasurePreserving (fun z : (ρ → κ → ℝ) × (ρ → ι → ℝ) => fun r => Yᵀ *ᵥ z.1 r + z.2 r)
      ((rows ρ (1:Matrix κ κ ℝ)).prod (rows ρ T)) (rows ρ (Yᵀ*Y+T)) := by
  have h := measurePreserving_pi (fun _ : ρ => (row (1:Matrix κ κ ℝ)).prod (row T))
    (fun _ => row (Yᵀ*Y+T)) (fun _ => row_mixture Y hT)
  exact h.comp (measurePreserving_arrowProdEquivProdArrow (κ → ℝ) (ι → ℝ) ρ
    (fun _ => row (1:Matrix κ κ ℝ)) (fun _ => row T)).symm

theorem test_mixture (Y : Matrix κ ι ℝ) {T : Matrix ι ι ℝ} (hT : T.PosSemidef)
    (f : (ρ → ι → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ X, f X ∂rows ρ (Yᵀ*Y+T)) =
    ∫⁻ Z, (∫⁻ X, f X ∂shiftedRows T (color Yᵀ Z)) ∂rows ρ (1:Matrix κ κ ℝ) := by
  have h := rows_mixture (ρ := ρ) Y hT
  rw [← h.map_eq,lintegral_map hf h.measurable,lintegral_prod]
  · apply lintegral_congr
    intro Z
    rw [← (add_means T (color Yᵀ Z)).map_eq,lintegral_map hf (add_means T (color Yᵀ Z)).measurable]
    rfl
  · exact (hf.comp h.measurable).aemeasurable

end
end ConfidenceBalls.MultiGaussian
