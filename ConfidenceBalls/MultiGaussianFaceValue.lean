module

public import ConfidenceBalls.MultiGaussianFaceFibers

/-! The facewise limiting program, optimized over every admissible
retained subset and all explanations of the same diagnostic. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def admissible (G : Full ι) (I J : Finset ι) (τ cut : ℝ) (H : Matrix I I ℝ) :=
  J⊆I ∧ (∀i,H i i≤cut) ∧ jointAccept (fun j : localFace I J=>j.val) (diag (design G I)) τ 1 H

def values (G : Full ι) (F : Finset (Finset ι)) (J : Finset ι) (τ cut B : ℝ) : Set ℝ :=
  {z | z=0 ∨ ∃ (I : Finset ι) (H : Matrix I I ℝ), admissible G I J τ cut H ∧
    z∈Fiber.value H '' convexHull ℝ (fiber (design G I) (localFaces F I) τ B H)}

def frontier (G : Full ι) (F : Finset (Finset ι)) (J : Finset ι) (τ cut B : ℝ) :=
  sSup (values G F J τ cut B)

private theorem fiber_hull_le (G : Full ι) (F : Finset (Finset ι)) (H : Matrix ι ι ℝ)
    (τ B : ℝ) {P : Fiber.Point ι} (hp : P∈convexHull ℝ (fiber G F τ B H)) :
    Fiber.value H P≤B := by
  have hn : (fiber G F τ B H).Nonempty := by
    by_contra! h;simp [h] at hp
  have h0 (p : Fiber.Point ι) (h : p∈fiber G F τ B H) : Fiber.loss H p 0≤B := by
    obtain ⟨_,_,S,hs,_,_,rfl⟩:=h
    simpa [Fiber.loss,Gram.loss,pt] using hs none
  exact (Fiber.lower (fiber_pd G F τ B H hn) P 0).trans (Fiber.extend_to_hull H h0 P hp)

omit [Fintype ι] in
theorem values_bounded (G : Full ι) (F : Finset (Finset ι)) (J : Finset ι) (τ cut B : ℝ) :
    BddAbove (values G F J τ cut B) := by
  refine ⟨max 0 B,?_⟩
  rintro z (rfl|⟨I,H,_,P,hP,rfl⟩)
  · exact le_max_left ..
  · exact (fiber_hull_le _ _ _ _ _ hP).trans (le_max_right ..)

omit [Fintype ι] in
theorem frontier_nonneg (G : Full ι) (F : Finset (Finset ι)) (J : Finset ι) (τ cut B : ℝ) :
    0≤frontier G F J τ cut B := le_csSup (values_bounded ..) (Or.inl rfl)

omit [Fintype ι] in
theorem local_value_le (G : Full ι) (F : Finset (Finset ι)) (I J : Finset ι) (τ cut B : ℝ)
    (H : Matrix I I ℝ) (h : admissible G I J τ cut H)
    (hn : (fiber (design G I) (localFaces F I) τ B H).Nonempty) :
    max 0 (sSup (Fiber.value H '' convexHull ℝ (fiber (design G I) (localFaces F I) τ B H)))≤
      frontier G F J τ cut B := by
  apply max_le (frontier_nonneg ..)
  apply csSup_le (hn.convexHull.image _)
  intro z hz
  exact le_csSup (values_bounded ..) (Or.inr ⟨I,H,h,hz⟩)

end
end ConfidenceBalls.MultiFace
