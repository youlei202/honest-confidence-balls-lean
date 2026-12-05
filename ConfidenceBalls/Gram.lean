module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic

@[expose] public section

/-! Quadratic loss and its optimizing weights for a finite set of studies. -/

namespace ConfidenceBalls.Gram

open Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι]

def loss (S : Matrix ι ι ℝ) (w : ι → ℝ) : ℝ := w ⬝ᵥ (S *ᵥ w)

/-- Affine study weights, in the coordinates of the original studies. -/
def AffineWeight (w : ι → ℝ) : Prop := w ⬝ᵥ 1 = 1

variable [DecidableEq ι]

noncomputable def precision (S : Matrix ι ι ℝ) : ℝ := (1 : ι → ℝ) ⬝ᵥ (S⁻¹ *ᵥ 1)
noncomputable def value (S : Matrix ι ι ℝ) : ℝ := (precision S)⁻¹
noncomputable def weights (S : Matrix ι ι ℝ) : ι → ℝ := value S • (S⁻¹ *ᵥ 1)

omit [DecidableEq ι] in
theorem symm_pair {S : Matrix ι ι ℝ} (h : S.IsSymm) (u v : ι → ℝ) :
    u ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (S *ᵥ u) := by
  simpa only [h.eq] using S.dotProduct_transpose_mulVec u v

theorem solve {S : Matrix ι ι ℝ} (h : S.PosDef) (u : ι → ℝ) :
    S *ᵥ (S⁻¹ *ᵥ u) = u := by
  rw [mulVec_mulVec, S.mul_nonsing_inv ((isUnit_iff_isUnit_det S).mp h.isUnit), one_mulVec]

omit [DecidableEq ι] in
theorem loss_nonneg {S : Matrix ι ι ℝ} (h : S.PosSemidef) (w : ι → ℝ) :
    0 ≤ loss S w := by simpa [loss] using h.dotProduct_mulVec_nonneg w

omit [DecidableEq ι] in
theorem loss_pos {S : Matrix ι ι ℝ} (h : S.PosDef) {w : ι → ℝ} (hw : w ≠ 0) :
    0 < loss S w := by simpa [loss] using h.dotProduct_mulVec_pos hw

variable [Nonempty ι]

theorem precision_pos {S : Matrix ι ι ℝ} (h : S.PosDef) : 0 < precision S :=
  loss_pos h.inv one_ne_zero

theorem weights_affine {S : Matrix ι ι ℝ} (h : S.PosDef) : AffineWeight (weights S) := by
  unfold AffineWeight weights value
  rw [smul_dotProduct, dotProduct_comm _ (1 : ι → ℝ)]
  exact inv_mul_cancel₀ (precision_pos h).ne'

omit [Nonempty ι] in
theorem normal_equations {S : Matrix ι ι ℝ} (h : S.PosDef) :
    S *ᵥ weights S = value S • 1 := by rw [weights, mulVec_smul, solve h]

theorem loss_weights {S : Matrix ι ι ℝ} (h : S.PosDef) : loss S (weights S) = value S := by
  rw [loss, normal_equations h, dotProduct_smul, (weights_affine h : weights S ⬝ᵥ 1 = 1)]
  simp

/-- Exact error in using any other affine weight. This also proves uniqueness. -/
theorem excess_loss {S : Matrix ι ι ℝ} (h : S.PosDef) {w : ι → ℝ} (hw : AffineWeight w) :
    loss S w = value S + loss S (w - weights S) := by
  have hσ := symm_pair h.isHermitian.isSymm (weights S) w
  have hx : w ⬝ᵥ (S *ᵥ weights S) = value S := by
    rw [normal_equations h, dotProduct_smul, (hw : w ⬝ᵥ 1 = 1)]
    simp
  have hy := loss_weights h
  unfold loss at hy ⊢
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hσ, hx, hy]
  ring

theorem optimal {S : Matrix ι ι ℝ} (h : S.PosDef) {w : ι → ℝ} (hw : AffineWeight w) :
    value S ≤ loss S w := by
  rw [excess_loss h hw]
  exact le_add_of_nonneg_right (loss_nonneg h.posSemidef _)

theorem optimizer_unique {S : Matrix ι ι ℝ} (h : S.PosDef) {w : ι → ℝ} (hw : AffineWeight w) :
    loss S w = value S ↔ w = weights S := by
  constructor
  · intro heq
    by_contra hn
    have := loss_pos h (sub_ne_zero.mpr hn)
    linarith [excess_loss h hw]
  · rintro rfl
    exact loss_weights h

theorem value_isLeast {S : Matrix ι ι ℝ} (h : S.PosDef) :
    IsLeast (loss S '' {w | AffineWeight w}) (value S) := by
  refine ⟨⟨weights S, weights_affine h, loss_weights h⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact optimal h hw

theorem value_mono {S T : Matrix ι ι ℝ} (hS : S.PosDef) (hT : T.PosDef)
    (hle : ∀ w, loss S w ≤ loss T w) : value S ≤ value T :=
  (optimal hS (weights_affine hT)).trans ((hle _).trans_eq (loss_weights hT))

/-- Deterministic upper and lower bounds on the matrix concentration event in
the supplement's theorem on the high-dimensional radius for many studies. -/
theorem empirical_sandwich {S V E : Matrix ι ι ℝ} (hV : V.PosDef) (hE : E.PosDef)
    {ε ζ : ℝ} (hε : 0 ≤ ε) (hζ : ζ < 1)
    (hS : ∀ w, loss S w ≤ (1 + ε) * loss V w)
    (hlo : ∀ w, (1 - ζ) * loss V w ≤ loss E w)
    (hhi : ∀ w, loss E w ≤ (1 + ζ) * loss V w) :
    loss S (weights E) ≤ (1 + ε) * value E / (1 - ζ) ∧
    (1 + ε) * value E / (1 - ζ) ≤
      (1 + ε) * (1 + ζ) * value V / (1 - ζ) := by
  have hden : 0 < 1 - ζ := by linarith
  have hfactor : 0 ≤ 1 + ε := by linarith
  have h₁ := hlo (weights E)
  rw [loss_weights hE] at h₁
  have h₂ := (optimal hE (weights_affine hV)).trans (hhi (weights V))
  rw [loss_weights hV] at h₂
  constructor
  · apply (hS _).trans
    apply (le_div_iff₀ hden).mpr
    calc
      _ = (1 + ε) * ((1 - ζ) * loss V (weights E)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hfactor
  · apply div_le_div_of_nonneg_right _ hden.le
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left h₂ hfactor

end ConfidenceBalls.Gram
