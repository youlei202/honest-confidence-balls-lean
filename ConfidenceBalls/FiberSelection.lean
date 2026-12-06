module

public import ConfidenceBalls.Fiber
public import ConfidenceBalls.LowerSelection

/-! Measurable reporting weights for a union of possible explanations at
an observed diagnostic Gram. No continuity of the optimizer across labels
is needed. The additive tolerance can be chosen arbitrarily small. -/

@[expose] public section

namespace ConfidenceBalls.Fiber

open MeasureTheory Set Matrix TopologicalSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Diag (ι : Type*) := Matrix ι ι ℝ

def worstAt (F : Diag ι → Set (Point ι)) (H : Diag ι) (w : ι → ℝ) :=
  sSup ((fun P => max 0 (loss H P w)) '' F H)

omit [DecidableEq ι] in
theorem worst_nonneg (F : Diag ι → Set (Point ι)) (hF : ∀ H, IsCompact (F H))
    (H : Diag ι) (w : ι → ℝ) : 0≤worstAt F H w := by
  rcases (F H).eq_empty_or_nonempty with he | ⟨P,hP⟩
  · simp [worstAt,he,Real.sSup_empty]
  · have hb := (hF H).bddAbove_image (f := fun P => max 0 (loss H P w)) ((continuous_const.max (continuous_loss H w)).continuousOn)
    exact (le_max_left 0 _).trans (le_csSup hb (mem_image_of_mem _ hP))

omit [DecidableEq ι] in
theorem covers_point (F : Diag ι → Set (Point ι)) (hF : ∀ H, IsCompact (F H))
    (H : Diag ι) (w : ι → ℝ) (P : Point ι) (hP : P∈F H) : loss H P w≤worstAt F H w := by
  have hb := (hF H).bddAbove_image (f := fun P => max 0 (loss H P w)) ((continuous_const.max (continuous_loss H w)).continuousOn)
  exact (le_max_right 0 _).trans (le_csSup hb (mem_image_of_mem _ hP))

omit [DecidableEq ι] in
theorem measurable_worst (F : Diag ι → Set (Point ι)) (hF : ∀ H, IsCompact (F H))
    (hg : IsSigmaCompact {v : Diag ι × Point ι | v.2∈F v.1}) (w : ι → ℝ) :
    Measurable fun H => worstAt F H w := by
  obtain ⟨K,hK,he⟩ := hg
  let f (z : Diag ι × Point ι) := max 0 (loss z.1 z.2 w)
  have hc : Continuous f := by unfold f loss Gram.loss Matrix.mulVec dotProduct; fun_prop
  apply measurable_of_Ioi
  intro b
  by_cases hb : b<0
  · have ha : (fun H => worstAt F H w) ⁻¹' Ioi b=univ :=
      eq_univ_of_forall (fun H => hb.trans_le (worst_nonneg F hF H w))
    rw [ha]
    exact MeasurableSet.univ
  let test (q : ℚ) (n : ℕ) := Prod.fst '' (K n ∩ {v | (q:ℝ)≤f v})
  have ht (q : ℚ) (n : ℕ) : IsCompact (test q n) :=
    ((hK n).inter_right (isClosed_le continuous_const hc)).image continuous_fst
  have eqs : (fun H => worstAt F H w) ⁻¹' Ioi b = ⋃ q : {q : ℚ // b<(q:ℝ)}, ⋃ n, test q.1 n := by
    ext H
    constructor
    · intro hz
      have hn : (F H).Nonempty := by
        by_contra! h
        simp [worstAt,h,Real.sSup_empty,hb] at hz
      obtain ⟨_,⟨P,hP,rfl⟩,hp⟩ := exists_lt_of_lt_csSup (hn.image _) hz
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hp
      have hm : (H,P)∈⋃ n,K n := by rw [he]; exact hP
      obtain ⟨n,hn⟩ := mem_iUnion.mp hm
      exact mem_iUnion.mpr ⟨⟨q,hq⟩,mem_iUnion.mpr ⟨n,(H,P),⟨hn,hq'.le⟩,rfl⟩⟩
    · intro hz
      obtain ⟨q,hq⟩ := mem_iUnion.mp hz
      obtain ⟨n,⟨⟨H',P⟩,⟨hP,hf⟩,rfl⟩⟩ := mem_iUnion.mp hq
      have hPH : P∈F H' := by
        have hmem : (H',P)∈⋃ n,K n := mem_iUnion.mpr ⟨n,hP⟩
        rwa [he] at hmem
      have hmax : max 0 (loss H' P w)≤worstAt F H' w :=
        max_le (worst_nonneg F hF H' w) (covers_point F hF H' w P hPH)
      exact q.property.trans_le (hf.trans hmax)
  rw [eqs]
  exact MeasurableSet.iUnion (fun q => MeasurableSet.iUnion (fun n => (ht q.1 n).measurableSet))

/-- The selected affine weights cover every Gram in the realized fiber.
At every nonempty fiber their reported squared radius differs from its
convex-hull minimax value by at most the prescribed tolerance. -/
theorem measurable_minimax (F : Diag ι → Set (Point ι)) (hF : ∀ H, IsCompact (F H))
    (hg : IsSigmaCompact {v : Diag ι × Point ι | v.2∈F v.1})
    (hpd : ∀ H, (F H).Nonempty → H.PosDef) {ε : ℝ} (hε : 0<ε) :
    ∃ (w : Diag ι → (ι → ℝ)) (R : Diag ι → ℝ), Measurable w ∧ Measurable R ∧
      (∀ H, 0≤R H) ∧ (∀ H P, P∈F H → loss H P (w H)≤R H) ∧
      ∀ H, (F H).Nonempty → R H ≤ max 0 (sSup (value H '' convexHull ℝ (F H)))+ε := by
  classical
  let grid := denseSeq (ι → ℝ)
  let f (n : ℕ) (H : Diag ι) := worstAt F H (grid n)
  let best (H : Diag ι) := ⨅ n, f n H
  have hf n : Measurable (f n) := measurable_worst F hF hg _
  have hb : Measurable best := Measurable.iInf hf
  have hpos H : 0≤best H := le_ciInf (fun n => worst_nonneg F hF H _)
  have hex H : ∃ n, f n H<best H+ε := exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε)
  let pick (H : Diag ι) := Nat.find (hex H)
  have hmeas : Measurable pick := measurable_find hex (fun n => measurableSet_lt (hf n) (hb.add measurable_const))
  refine ⟨fun H => grid (pick H),fun H => best H+ε,(measurable_of_countable grid).comp hmeas,
    hb.add measurable_const,fun H => add_nonneg (hpos H) hε.le,
    fun H P hP => (covers_point F hF H _ P hP).trans (Nat.find_spec (hex H)).le,?_⟩
  intro H hne
  apply add_le_add_left
  obtain ⟨w,hw⟩ := (minimax (hpd H hne) hne (hF H).isBounded).1
  let v := max 0 (sSup (value H '' convexHull ℝ (F H)))
  have hcap : worstAt F H w≤v := by
    apply csSup_le (hne.image _)
    rintro _ ⟨P,hP,rfl⟩
    exact max_le_max_left 0 (hw P hP)
  have hc : Continuous (worstAt F H) := (hF H).continuous_sSup (f := fun u P => max 0 (loss H P u))
    (by change Continuous (fun z : (ι → ℝ) × Point ι => max 0 (loss H z.2 z.1))
        unfold loss Gram.loss Matrix.mulVec dotProduct; fun_prop)
  change best H≤v
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  obtain ⟨j,hj⟩ := (denseRange_denseSeq (ι → ℝ)).exists_mem_open
    (isOpen_lt hc continuous_const) ⟨w,hcap.trans_lt ht⟩
  have hbd : BddBelow (range fun n => f n H) := ⟨0,fun _ ⟨n,hn⟩ => hn ▸ worst_nonneg F hF H _⟩
  exact (ciInf_le hbd j).trans (le_of_lt hj)

end
end ConfidenceBalls.Fiber
