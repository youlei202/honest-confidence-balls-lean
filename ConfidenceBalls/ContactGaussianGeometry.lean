module

public import ConfidenceBalls.ContactGaussianStrict

/-! Strict overlap below the maximal bias, a unique common diagnostic at that
bias, and disjoint closed sublevels above it, for any three-study design. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

/-- This threshold is calculated from the two actual shifted Gaussian
variational programs. Both rates are exactly one at the unique contact. -/
theorem paper_contact_geometry {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ)
    (i j : Fin 2) (hij : i≠j) :
    let B:=squaredContact τ G i j
    let N (H : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ):=rankRate (Fin 2) τ G (registry i) b H
    let J:=freeRate (Fin 2) τ G (registry j)
    0<B ∧ (∃! H : Matrix (Fin 2) (Fin 2) ℝ, H.PosDef ∧ N H B≤1 ∧ J H≤1) ∧
    (∀ H : Matrix (Fin 2) (Fin 2) ℝ, H.PosDef → N H B≤1 → J H≤1 → N H B=1 ∧ J H=1) ∧
    ∀ b≥0, ((∃H : Matrix (Fin 2) (Fin 2) ℝ,H.PosDef ∧ N H b<1 ∧ J H<1) ↔ b<B) ∧
      ((∃H : Matrix (Fin 2) (Fin 2) ℝ,H.PosDef ∧ N H b≤1 ∧ J H≤1) ↔ b≤B) := by
  obtain ⟨c,hc,hb⟩:=registryContact hG hτ i j hij
  have hn : registry j≠0 := by intro hf;have hh:=congrFun hf j;simp [registry] at hh
  have sc:=rank_strictly_convex (0 : Fin 2) hG hτ c.bias_pos.le (registry i)
  have fc:=free_convex (0 : Fin 2) hτ hG hn
  have n0:=(central_trial (0 : Fin 2) hτ hG hG (registry i)).1
  have j0:=(central_trial (0 : Fin 2) hτ hG hG (registry j)).2
  rw [divergence_self hG,mul_zero] at n0 j0
  have low {b : ℝ} (h : 0≤b) (h' : b<c.bias) := c.overlapBelow (rank_convex (0 : Fin 2) hτ hG (registry i)) fc
    (hG.smul hτ) (n0.trans_lt zero_lt_one) (j0.trans_lt zero_lt_one) h h'
  dsimp only
  rw [← hb]
  refine ⟨c.bias_pos,⟨c.point,⟨c.point_mem,c.nominal_eq.le,c.competing_eq.le⟩,?_⟩,?_,?_⟩
  · rintro H ⟨hH,hN,hJ⟩
    exact c.uniqueAtContact sc fc hH hN hJ
  · intro H hH hN hJ
    exact (c.equalitiesAtContact hH hN hJ).2
  · intro b hb'
    constructor
    · constructor
      · rintro ⟨H,hH,hN,hJ⟩
        by_contra! hn
        rcases hn.eq_or_lt with rfl | h
        · exact hN.ne (c.equalitiesAtContact hH hN.le hJ.le).2.1
        · exact Set.disjoint_left.mp (c.disjointAbove h) ⟨hH,hN.le⟩ ⟨hH,hJ.le⟩
      · exact low hb'
    · constructor
      · rintro ⟨H,hH,hN,hJ⟩
        exact le_of_not_gt fun h=>Set.disjoint_left.mp (c.disjointAbove h) ⟨hH,hN⟩ ⟨hH,hJ⟩
      · intro le
        rcases le.eq_or_lt with rfl | h
        · exact ⟨c.point,c.point_mem,c.nominal_eq.le,c.competing_eq.le⟩
        · obtain ⟨H,hH,hN,hJ⟩:=low hb' h
          exact ⟨H,hH,hN.le,hJ.le⟩

end
end ConfidenceBalls.Contact
