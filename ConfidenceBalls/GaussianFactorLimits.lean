module

public import ConfidenceBalls.GaussianFactorTests
public import ConfidenceBalls.SingleLowerPower

/-! Vanishing of arbitrary tests under a common Gaussian reference when
the cost of realizing it from the nominal means is strictly below their
confidence exponent. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem factor_small (d : ℕ → ℕ) [∀ n, NeZero (d n)] (hd : Tendsto (fun n => (d n:ℝ)) atTop atTop)
    {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) (Y : Matrix κ ι ℝ)
    (A : ℕ → Matrix κ κ ℝ → Matrix κ ι ℝ) {η u V a : ℝ} (hη : 0<η) (hua : u<a)
    (hc : ∀ᶠ n in atTop, ∀ H, H.PosSemidef → H∈box 1 η → divergence G T+factorTrace G (Y-A n H) H/2≤u)
    (hv : ∀ᶠ n in atTop, ∀ H, H.PosSemidef → H∈box 1 η → factorVariance G T (Y-A n H) H≤V)
    (f : (n : ℕ) → (Fin (d n) → ι → ℝ) → ℝ≥0∞) (hf : ∀ n, Measurable (f n))
    (h1 : ∀ n X,f n X≤1) (C : ℝ≥0∞) (hC : C≠⊤)
    (hsmall : ∀ᶠ n in atTop, ∀ Z : Fin (d n) → κ → ℝ, empirical Z∈box 1 η →
      (∫⁻X,f n X ∂shiftedRows G (color (A n (empirical Z))ᵀ Z))≤C*SingleLower.ee (-a*(d n:ℝ))) :
    Tendsto (fun n => ∫⁻X,f n X ∂rows (Fin (d n)) (Yᵀ*Y+T)) atTop (𝓝 0) := by
  let s := slope G T+1
  let ε := (a-u)/(2*s)
  have hs : 0<s := by dsimp [s];linarith [slope_nonneg G T]
  have hε : 0<ε := div_pos (sub_pos.mpr hua) (by positivity)
  have hm : 0<a-(u+s*ε) := by
    have e : s*ε=(a-u)/2 := by dsimp [ε];field_simp
    linarith
  let e (n : ℕ) := C*SingleLower.ee (-(a-(u+s*ε))*(d n:ℝ))+
    (ENNReal.ofReal (varianceSum T/((d n:ℝ)*ε^2))+ENNReal.ofReal (V/((d n:ℝ)*ε^2)))+
    ENNReal.ofReal (varianceSum (1 : Matrix κ κ ℝ)/((d n:ℝ)*η^2))
  have damp (b : ℝ) {x : ℝ} (hx : 0<x) :
      Tendsto (fun n => ENNReal.ofReal (b/((d n:ℝ)*x^2))) atTop (𝓝 0) := by
    have hz : Tendsto (fun n => b/((d n:ℝ)*x^2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hd.atTop_mul_const (by positivity : 0<x^2))
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz
  have hex := ENNReal.Tendsto.const_mul (SingleLower.ee_vanish _ hd hm) (a := C) (Or.inr hC)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (hex.add ((damp (varianceSum T) hε).add (damp V hε))).add (damp (varianceSum (1:Matrix κ κ ℝ)) hη)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hc,hv,hsmall] with n hn hn' hsn
  apply (factor_test hG hT Y (A n) hη hε (f n) (hf n) (h1 n) hsn hn hn').trans_eq
  simp only [Fintype.card_fin,e]
  congr 2
  change SingleLower.ee ((d n:ℝ)*(u+s*ε))*(C*SingleLower.ee (-a*(d n:ℝ)))=_
  rw [mul_left_comm,← SingleLower.ee_add]
  congr 2
  ring

end
end ConfidenceBalls.MultiGaussian
