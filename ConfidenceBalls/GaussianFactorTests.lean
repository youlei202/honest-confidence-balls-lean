module

public import ConfidenceBalls.GaussianGramRate

/-! A common central Gaussian reference for restricted means. The feasible
mean used at each orientation may depend on its sample Gram. This allows
the mean to be placed on an exact orbit without changing the reference. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq ι] [DecidableEq κ]

theorem factor_test [Nonempty ρ] {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef)
    (Y : Matrix κ ι ℝ) (A : Matrix κ κ ℝ → Matrix κ ι ℝ) {η ε : ℝ} (hη : 0<η) (hε : 0<ε)
    (f : (ρ → ι → ℝ) → ℝ≥0∞) (hf : Measurable f) (h1 : ∀ X,f X≤1) {e : ℝ≥0∞} {u V : ℝ}
    (hsmall : ∀ Z : ρ → κ → ℝ, empirical Z∈box 1 η →
      (∫⁻X,f X ∂shiftedRows G (color (A (empirical Z))ᵀ Z))≤e)
    (hcost : ∀ H, H.PosSemidef → H∈box 1 η → divergence G T+factorTrace G (Y-A H) H/2≤u)
    (hvar : ∀ H, H.PosSemidef → H∈box 1 η → factorVariance G T (Y-A H) H≤V) :
    let d : ℝ := Fintype.card ρ
    (∫⁻X,f X ∂rows ρ (Yᵀ*Y+T)) ≤
      ENNReal.ofReal (exp (d*(u+(slope G T+1)*ε)))*e+
      (ENNReal.ofReal (varianceSum T/(d*ε^2))+ENNReal.ofReal (V/(d*ε^2)))+
      ENNReal.ofReal (varianceSum (1 : Matrix κ κ ℝ)/(d*η^2)) := by
  let d : ℝ := Fintype.card ρ
  have hd : 0<d := by dsimp [d];exact_mod_cast Fintype.card_pos
  let P := rows ρ (1:Matrix κ κ ℝ)
  let good : Set (ρ → κ → ℝ) := empirical ⁻¹' box 1 η
  let g (Z : ρ → κ → ℝ) := ∫⁻X,f X ∂shiftedRows T (color Yᵀ Z)
  have hg (Z : ρ → κ → ℝ) : g Z≤1 := by
    let _ : IsProbabilityMeasure (shiftedRows T (color Yᵀ Z)) :=
      inferInstanceAs (IsProbabilityMeasure (shiftedRows T (Matrix.of (color Yᵀ Z))))
    exact (lintegral_mono h1).trans_eq (by simp)
  have hgood : MeasurableSet good := measurable_empirical (measurable_box _ _)
  let cap := ENNReal.ofReal (exp (d*(u+(slope G T+1)*ε)))*e+
    (ENNReal.ofReal (varianceSum T/(d*ε^2))+ENNReal.ofReal (V/(d*ε^2)))
  have hb (Z : ρ → κ → ℝ) (hz : Z∈good) : g Z≤cap := by
    let C := Y-A (empirical Z)
    have h := shifted_test hG hT (Matrix.of (color (A (empirical Z))ᵀ Z)) (Matrix.of (color Yᵀ Z)) hε f hf h1
    dsimp only at h
    have hs : shiftEnergy G (Matrix.of (color Cᵀ Z))=d*factorTrace G C (empirical Z) := energy_of_factor G C Z
    have hvv : shiftVariance G T (Matrix.of (color Cᵀ Z))=d*factorVariance G T C (empirical Z) := variance_of_factor G T C Z
    rw [color_difference,hs,hvv] at h
    apply h.trans
    have hc := mul_le_mul_of_nonneg_left (hcost (empirical Z) (empirical_psd Z) hz) hd.le
    have hv := hvar (empirical Z) (empirical_psd Z) hz
    apply add_le_add
    · apply mul_le_mul' _ (hsmall Z hz)
      apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
      change d*(divergence G T+(slope G T+1)*ε)+d*factorTrace G C (empirical Z)/2≤_
      nlinarith
    · apply add_le_add_right
      apply ENNReal.ofReal_le_ofReal
      change d*factorVariance G T C (empirical Z)/(d*ε)^2≤V/(d*ε^2)
      rw [mul_pow,show d^2*ε^2=d*(d*ε^2) by ring,mul_div_mul_left _ _ hd.ne']
      exact div_le_div_of_nonneg_right hv (by positivity)
  rw [test_mixture Y hT.posSemidef f hf]
  change (∫⁻ Z,g Z ∂P) ≤ cap+_
  rw [← lintegral_add_compl g hgood]
  apply add_le_add
  · calc
      _ ≤ ∫⁻ _ in good,cap ∂P := setLIntegral_mono' hgood hb
      _ ≤ cap := by rw [setLIntegral_const];exact mul_le_of_le_one_right' (show P good≤1 from prob_le_one)
  · calc
      _ ≤ ∫⁻ _ in goodᶜ,1 ∂P := lintegral_mono hg
      _ = P goodᶜ := by simp
      _ ≤ _ := by
        rw [← ofReal_measureReal (measure_ne_top P goodᶜ)]
        exact ENNReal.ofReal_le_ofReal (box_failure (ρ := ρ) (T := (1:Matrix κ κ ℝ)) Matrix.PosSemidef.one hη)

end
end ConfidenceBalls.MultiGaussian
