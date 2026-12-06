module

public import ConfidenceBalls.GaussianFaceReference
public import ConfidenceBalls.TraceCovariance
public import ConfidenceBalls.GramReflection

/-! Conditional Gaussian experiments for the lower bound. Joint Gaussian
row laws with the same diagnostic covariance may have different anchor
regressions. They admit exact simulations from the same diagnostic law. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory TraceGaussian TraceCovariance
open scoped ENNReal Topology

noncomputable section

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq ι] [DecidableEq κ]

private theorem lift_center (G : Matrix ι ι ℝ) :
    MeasurePreserving (WithLp.toLp 2) (row G) (multivariateGaussian 0 G) := by
  refine ⟨by fun_prop,?_⟩
  rw [row,Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

theorem independent_row_blocks {V : Matrix ι ι ℝ} {H : Matrix κ κ ℝ}
    (hV : V.PosSemidef) (hH : H.PosSemidef) :
    MeasurePreserving (fun z : (ι→ℝ) × (κ→ℝ) => Sum.elim z.1 z.2)
      ((row V).prod (row H)) (row (fromBlocks V 0 0 H)) := by
  have hp := (independent_coordinates hV hH 0 0).comp ((lift_center V).prod (lift_center H))
  have hz : pack ((0:E ι),(0:E κ))=0 := by ext j;cases j <;> rfl
  rw [hz] at hp
  have ho : MeasurePreserving WithLp.ofLp (multivariateGaussian 0 (fromBlocks V 0 0 H)) (row (fromBlocks V 0 0 H)) :=
    ⟨by fun_prop,rfl⟩
  exact ho.comp hp

def regressionCov (V : Matrix ι ι ℝ) (H : Matrix κ κ ℝ) (W : Matrix ι κ ℝ) :=
  fromBlocks (V+W*H*Wᵀ) (W*H) (H*Wᵀ) H

theorem regression_rows {V : Matrix ι ι ℝ} {H : Matrix κ κ ℝ} (hV : V.PosSemidef)
    (hH : H.PosSemidef) (W : Matrix ι κ ℝ) :
    MeasurePreserving (fun z : (ρ→ι→ℝ) × (ρ→κ→ℝ) =>
      fun r => Sum.elim (z.1 r+W*ᵥz.2 r) (z.2 r))
      ((rows ρ V).prod (rows ρ H)) (rows ρ (regressionCov V H W)) := by
  have hp := (measurePreserving_pi (fun _ : ρ => (row V).prod (row H))
    (fun _ => row (fromBlocks V 0 0 H)) (fun _ => independent_row_blocks hV hH)).comp
    (measurePreserving_arrowProdEquivProdArrow (ι→ℝ) (κ→ℝ) ρ (fun _ => row V) (fun _ => row H)).symm
  let A := fromBlocks (1:Matrix ι ι ℝ) W 0 (1:Matrix κ κ ℝ)
  have hc : A*fromBlocks V 0 0 H*Aᵀ=regressionCov V H W := by
    simp [A,regressionCov,fromBlocks_transpose,fromBlocks_multiply]
  have hr := contrast_rows (ρ := ρ) (diag_psd hV hH) A
  rw [hc] at hr
  have eqf (z : (ρ→ι→ℝ) × (ρ→κ→ℝ)) (r : ρ) :
      A*ᵥSum.elim (z.1 r) (z.2 r)=Sum.elim (z.1 r+W*ᵥz.2 r) (z.2 r) := by
    simp [A,fromBlocks_mulVec,Function.comp_def]
  convert hr.comp hp using 1
  · funext z r
    exact (eqf z r).symm
  · rfl

end
end ConfidenceBalls.MultiGaussian
