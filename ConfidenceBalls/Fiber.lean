module

public import ConfidenceBalls.Gram
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Minimax on one observed difference Gram. In anchor coordinates a latent
Gram has free entries `(x,z)` and fixed positive definite diagnostic block `H`.
The proof constructs one center and permits nonconvex sets of explanations. -/

@[expose] public section

namespace ConfidenceBalls.Fiber

open Matrix Set
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Point (ι : Type*) := ℝ × (ι → ℝ)

noncomputable section

def loss (H : Matrix ι ι ℝ) (P : Point ι) (w : ι → ℝ) : ℝ :=
  P.1 + 2 * (P.2 ⬝ᵥ w) + Gram.loss H w

def value (H : Matrix ι ι ℝ) (P : Point ι) : ℝ := P.1 - Gram.loss H⁻¹ P.2

def center (H : Matrix ι ι ℝ) (P : Point ι) : ι → ℝ := -(H⁻¹ *ᵥ P.2)

theorem square_completion {H : Matrix ι ι ℝ} (hH : H.PosDef) (P : Point ι) (w : ι → ℝ) :
    loss H P w = value H P + Gram.loss H (w-center H P) := by
  unfold loss value center Gram.loss
  rw [sub_neg_eq_add, mulVec_add, Gram.solve hH, add_dotProduct, dotProduct_add, dotProduct_add]
  have h := Gram.symm_pair hH.isHermitian.isSymm (H⁻¹ *ᵥ P.2) w
  rw [Gram.solve hH] at h
  rw [h, dotProduct_comm w P.2, dotProduct_comm (H⁻¹ *ᵥ P.2) P.2]
  ring

theorem lower {H : Matrix ι ι ℝ} (hH : H.PosDef) (P : Point ι) (w : ι → ℝ) :
    value H P ≤ loss H P w := by
  rw [square_completion hH]
  exact le_add_of_nonneg_right (Gram.loss_nonneg hH.posSemidef _)

theorem attains {H : Matrix ι ι ℝ} (hH : H.PosDef) (P : Point ι) :
    loss H P (center H P) = value H P := by
  rw [square_completion hH, sub_self]
  simp [Gram.loss]

/-- At fixed diagnostics, the loss from mixing two explanations is exactly
quadratic in the mixing proportion. -/
theorem mixture (H : Matrix ι ι ℝ) (P Q : Point ι) (t : ℝ) :
    value H (P + t • (Q-P)) =
      (1-t)*value H P + t*value H Q +
      t*(1-t)*Gram.loss H⁻¹ (Q.2-P.2) := by
  change P.1 + t*(Q.1-P.1) - Gram.loss H⁻¹ (P.2 + t • (Q.2-P.2)) = _
  unfold value Gram.loss
  simp only [mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, smul_eq_mul]
  ring

theorem tangent {H : Matrix ι ι ℝ} (hH : H.PosDef) (P Q : Point ι) (t : ℝ) :
    value H (P + t • (Q-P)) =
      value H P + t*(loss H Q (center H P)-value H P) -
      t^2 * Gram.loss H⁻¹ (Q.2-P.2) := by
  rw [mixture H]
  unfold value loss center Gram.loss
  rw [mulVec_neg, Gram.solve hH, neg_dotProduct, dotProduct_neg, dotProduct_neg,
    mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  rw [dotProduct_comm (H⁻¹ *ᵥ P.2) P.2, Gram.symm_pair hH.inv.isHermitian.isSymm Q.2 P.2]
  ring

private theorem nonpos_of_quadratic {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → t*a ≤ t^2*b) : a ≤ 0 := by
  by_contra! ha
  have hb : 0 < |b| + 1 := by positivity
  let t := min 1 (a / (2*(|b|+1)))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht' : t ≤ 1 := min_le_left _ _
  have h1 := (le_div_iff₀ (by positivity : 0 < 2*(|b|+1))).mp
    (min_le_right 1 (a / (2*(|b|+1))))
  have h2 : t*a ≤ t*(t*b) := by simpa [pow_two, mul_assoc] using h t ht ht'
  have h3 := (mul_le_mul_iff_right₀ ht).mp h2
  have h4 : t*b ≤ t*|b| := mul_le_mul_of_nonneg_left (le_abs_self b) ht.le
  change t*(2*(|b|+1)) ≤ a at h1
  nlinarith

theorem supporting_center {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {F : Set (Point ι)} (hc : Convex ℝ F) {P : Point ι} (hP : P ∈ F)
    (hmax : IsMaxOn (value H) F P) {Q : Point ι} (hQ : Q ∈ F) :
    loss H Q (center H P) ≤ value H P := by
  apply sub_nonpos.mp
  apply nonpos_of_quadratic (b := Gram.loss H⁻¹ (Q.2-P.2))
  intro t ht ht'
  have hs := isMaxOn_iff.mp hmax _ (hc.add_smul_sub_mem hP hQ ⟨ht.le, ht'⟩)
  rw [tangent hH] at hs
  linarith

omit [DecidableEq ι] in
theorem loss_affine (H : Matrix ι ι ℝ) (P Q : Point ι) (w : ι → ℝ)
    {a b : ℝ} (hab : a+b=1) :
    loss H (a • P + b • Q) w = a*loss H P w + b*loss H Q w := by
  change a*P.1+b*Q.1 + 2*((a • P.2 + b • Q.2) ⬝ᵥ w) + Gram.loss H w = _
  unfold loss
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
  simp only [smul_eq_mul]
  linear_combination -(Gram.loss H w)*hab

omit [DecidableEq ι] in
theorem extend_to_hull (H : Matrix ι ι ℝ) {F : Set (Point ι)} {w : ι → ℝ} {r : ℝ}
    (h : ∀ P ∈ F, loss H P w ≤ r) : ∀ P ∈ convexHull ℝ F, loss H P w ≤ r := by
  apply convexHull_min (t := {P | loss H P w ≤ r}) (fun P hP => h P hP)
  intro P hP Q hQ a b ha hb hab
  change loss H (a • P + b • Q) w ≤ r
  rw [loss_affine _ _ _ _ hab]
  calc
    _ ≤ a*r+b*r := add_le_add (mul_le_mul_of_nonneg_left hP ha) (mul_le_mul_of_nonneg_left hQ hb)
    _ = r := by rw [← add_mul, hab, one_mul]

theorem continuous_value (H : Matrix ι ι ℝ) : Continuous (value H) := by
  unfold value Gram.loss Matrix.mulVec dotProduct
  fun_prop

omit [DecidableEq ι] in
theorem continuous_loss (H : Matrix ι ι ℝ) (w : ι → ℝ) :
    Continuous (fun P => loss H P w) := by
  unfold loss dotProduct
  fun_prop

/-- Primal–dual equality and attainment on any nonempty bounded fiber. Closure
handles a nonclosed fiber without changing its supremum. The set on the left
quantifies over one center for *every* original explanation. -/
theorem minimax {H : Matrix ι ι ℝ} (hH : H.PosDef) {F : Set (Point ι)}
    (hne : F.Nonempty) (hb : Bornology.IsBounded F) :
    IsLeast {r : ℝ | ∃ w, ∀ P ∈ F, loss H P w ≤ r}
      (sSup (value H '' convexHull ℝ F)) := by
  let K := closure (convexHull ℝ F)
  have hK : IsCompact K := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure, (isBounded_convexHull.mpr hb).closure⟩
  have hn := hne.convexHull (𝕜 := ℝ)
  obtain ⟨P, hP, hmax⟩ := hK.exists_isMaxOn hn.closure (continuous_value H).continuousOn
  have hval : sSup (value H '' convexHull ℝ F) = value H P := by
    have hu : ∀ Q ∈ convexHull ℝ F, value H Q ≤ value H P :=
      fun Q hQ => isMaxOn_iff.mp hmax Q (subset_closure hQ)
    have hbd : BddAbove (value H '' convexHull ℝ F) := by
      exact ⟨value H P, Set.forall_mem_image.mpr hu⟩
    apply le_antisymm (csSup_le (hn.image _) (Set.forall_mem_image.mpr hu))
    have hh : convexHull ℝ F ⊆ {Q | value H Q ≤ sSup (value H '' convexHull ℝ F)} :=
      fun Q hQ => le_csSup hbd ⟨Q,hQ,rfl⟩
    exact closure_minimal hh (isClosed_le (continuous_value H) continuous_const) hP
  rw [hval]
  refine ⟨⟨center H P, fun Q hQ => supporting_center hH (convex_convexHull ℝ F).closure
    hP hmax (subset_closure (subset_convexHull ℝ F hQ))⟩, ?_⟩
  rintro r ⟨w, hw⟩
  have hull : convexHull ℝ F ⊆ {Q | loss H Q w ≤ r} := fun Q hQ => extend_to_hull H hw Q hQ
  exact (lower hH P w).trans (closure_minimal hull (isClosed_le (continuous_loss H w) continuous_const) hP)

omit [Fintype ι] [DecidableEq ι] in
/-- Two nonempty convex label fibers may be mixed at the *same* diagnostic. -/
theorem two_labels {F G : Set (Point ι)} (hF : Convex ℝ F) (hG : Convex ℝ G)
    (h₁ : F.Nonempty) (h₂ : G.Nonempty) :
    convexHull ℝ (F ∪ G) = convexJoin ℝ F G := hF.convexHull_union hG h₁ h₂

end
end ConfidenceBalls.Fiber
