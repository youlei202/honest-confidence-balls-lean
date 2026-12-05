module

public import ConfidenceBalls.Fiber
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Measure.Real

/-! Mapping actual study summaries into the common-diagnostic minimax problem.
All sums here range over target coordinates or over auxiliary studies; the
same chosen weight is used for all target coordinates. -/

@[expose] public section

namespace ConfidenceBalls.Studies

open Matrix Set MeasureTheory
open scoped Matrix ENNReal

noncomputable section

variable {d k : Type*} [Fintype d] [Fintype k]

/-- Each column is an observed auxiliary study; the anchor is stored separately. -/
def differences (X : d → ℝ) (Y : Matrix d k ℝ) : Matrix d k ℝ := fun i j => Y i j-X i

def center (X : d → ℝ) (D : Matrix d k ℝ) (w : k → ℝ) : d → ℝ := X+D *ᵥ w
def diagGram (D : Matrix d k ℝ) : Matrix k k ℝ := D.transpose*D

def point (U : d → ℝ) (D : Matrix d k ℝ) : Fiber.Point k := (U ⬝ᵥ U, D.transpose *ᵥ U)

omit [Fintype d] [Fintype k] in
theorem translation_cancels (θ X : d → ℝ) (Y : Matrix d k ℝ) :
    differences (X+θ) (fun i j => Y i j+θ i) = differences X Y := by
  ext i j
  simp [differences]

omit [Fintype k] in
theorem diagnostic_gram_psd (D : Matrix d k ℝ) : (diagGram D).PosSemidef := by
  simpa [diagGram] using Matrix.posSemidef_conjTranspose_mul_self D

/-- The measured diagnostic contains no unknown translation. The target is
used only to evaluate the squared error of the reported center. -/
theorem error_identity (θ X : d → ℝ) (D : Matrix d k ℝ) (w : k → ℝ) :
    let e := center X D w-θ
    e ⬝ᵥ e = Fiber.loss (diagGram D) (point (X-θ) D) w := by
  dsimp only
  have he : center X D w - θ = (X-θ)+D *ᵥ w := by unfold center; abel
  rw [he, add_dotProduct, dotProduct_add, dotProduct_add]
  have h := D.dotProduct_transpose_mulVec w (X-θ)
  rw [dotProduct_comm w (D.transpose *ᵥ (X-θ))] at h
  have h' := D.dotProduct_transpose_mulVec w (D *ᵥ w)
  rw [mulVec_mulVec] at h'
  unfold Fiber.loss Gram.loss point diagGram
  dsimp only
  rw [h, h', dotProduct_comm (D *ᵥ w) (X-θ)]
  ring

variable [DecidableEq k]

/-- The exact saddle value gives one weight that covers every latent error
in the fiber associated with the observed differences. -/
theorem fiber_center (X : d → ℝ) (D : Matrix d k ℝ)
    (hH : (diagGram D).PosDef) {F : Set (Fiber.Point k)}
    (hne : F.Nonempty) (hb : Bornology.IsBounded F) :
    ∃ w : k → ℝ, ∀ θ : d → ℝ, point (X-θ) D ∈ F →
      (center X D w-θ) ⬝ᵥ (center X D w-θ) ≤
        sSup (Fiber.value (diagGram D) '' convexHull ℝ F) := by
  obtain ⟨w, hw⟩ := (Fiber.minimax hH hne hb).1
  refine ⟨w,fun θ hθ => ?_⟩
  rw [error_identity]
  exact hw _ hθ

omit [DecidableEq k] in
/-- On a joint-Gram acceptance event the selected weights cover; on a
diagnostic acceptance event the reported width is small. This is the joint
coverage-and-width event used in the definition of the paper's radius. -/
theorem joint_failure_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (θ : d → ℝ) (X : Ω → d → ℝ) (D : Ω → Matrix d k ℝ)
    (w : Matrix k k ℝ → k → ℝ) (width : Matrix k k ℝ → ℝ)
    (F : Matrix k k ℝ → Set (Fiber.Point k)) (A : Set (Matrix k k ℝ))
    {r : ℝ} {δ₁ δ₂ : ℝ≥0∞}
    (hcenter : ∀ H P, P ∈ F H → Fiber.loss H P (w H) ≤ width H)
    (hwidth : ∀ H ∈ A, width H ≤ r)
    (hjoint : μ {ω | point (X ω-θ) (D ω) ∉ F (diagGram (D ω))} ≤ δ₁)
    (hdiag : μ {ω | diagGram (D ω) ∉ A} ≤ δ₂) :
    μ {ω | let H := diagGram (D ω)
            let e := center (X ω) (D ω) (w H)-θ
            width H < e ⬝ᵥ e ∨ r < width H} ≤ δ₁+δ₂ := by
  apply (measure_mono (t := {ω | point (X ω-θ) (D ω) ∉ F (diagGram (D ω))} ∪
    {ω | diagGram (D ω) ∉ A}) ?_).trans ((measure_union_le _ _).trans (add_le_add hjoint hdiag))
  rintro ω (hm | hw)
  · left
    intro hG
    have := hcenter _ _ hG
    exact (not_lt_of_ge this) ((error_identity θ (X ω) (D ω) _).symm ▸ hm)
  · right
    exact fun hA => (not_lt_of_ge (hwidth _ hA)) hw

end
end ConfidenceBalls.Studies
