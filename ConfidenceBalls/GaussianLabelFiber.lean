module

public import ConfidenceBalls.GaussianOrbitRule
public import ConfidenceBalls.GaussianLabelUnits

/-! The observable minimax rule for any finite union of reliability labels
uses the whole diagnostic matrix. No truncation of the free-column bias
or of its observed length is needed for measurability. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

theorem union_fiber_graph (G : Full ι) (F : Finset (Finset ι)) {τ : ℝ} (hτ : 0<τ) :
    IsSigmaCompact {v : Matrix ι ι ℝ × Fiber.Point ι | v.2∈unionFiber G F τ v.1} := by
  let K (n:ℕ):={v : Matrix ι ι ℝ × Fiber.Point ι | v.2∈fiber G F τ n v.1}
  have he : {v : Matrix ι ι ℝ × Fiber.Point ι | v.2∈unionFiber G F τ v.1}=⋃n : ℕ,K n := by
    ext z
    constructor
    · rintro ⟨A,hA,S,hs,hd,hp⟩
      obtain ⟨n,hn⟩:=exists_nat_ge (∑i,|S i i|)
      refine mem_iUnion.mpr ⟨n,A,hA,S,fun i=>?_,hs,hd,hp⟩
      exact (le_abs_self _).trans ((Finset.single_le_sum (fun j _=>abs_nonneg (S j j)) (Finset.mem_univ i)).trans hn)
    · intro h
      obtain ⟨_,A,hA,S,_,hs,hd,hp⟩:=mem_iUnion.mp h
      exact ⟨A,hA,S,hs,hd,hp⟩
  rw [he]
  exact isSigmaCompact_iUnion_of_isCompact _ (fun n=>compact_graph G F hτ n)

theorem compact_union_fiber {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) {τ : ℝ} (hτ : 0<τ)
    (H : Matrix ι ι ℝ) : IsCompact (unionFiber G F τ H) := by
  let cut:=∑i,|H i i|
  have hh (i : ι) : H i i≤cut:=(le_abs_self _).trans (Finset.single_le_sum (fun j _=>abs_nonneg (H j j)) (Finset.mem_univ i))
  have he:=fiber_eq_union hG F hτ (root_safe hτ (hG.diag_pos (i:=none))) H hh
  rw [← he];apply compact_fiber G F hτ

theorem label_anchor_cap {G : Full ι} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ) (A : Finset ι)
    {S : Full ι} (h : jointAccept (incl A) G τ 1 S) : S none none≤configurationBound G τ := by
  have hh:=reliable_marginal hG (incl A) (incl_injective A) (fun _ : Unit=>none) (fun _ _ _=>Subsingleton.elim ..) hτ h
  exact scalar_le_cut hτ (hG.diag_pos (i:=none)) (root_safe hτ (hG.diag_pos (i:=none))) hh

theorem label_hull_cap {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) {τ : ℝ} (hτ : 0<τ) {H : Matrix ι ι ℝ}
    (hH : H.PosDef) {P : Fiber.Point ι} (h : P∈convexHull ℝ (unionFiber G F τ H)) :
    Fiber.value H P≤configurationBound G τ := by
  have cset : Convex ℝ {y : Fiber.Point ι | y.1≤configurationBound G τ} := by
    intro x hx y hy a b ha hb hab
    change a*x.1+b*y.1≤_
    change x.1≤_ at hx
    change y.1≤_ at hy
    have hh:=add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    rwa [← add_mul,hab,one_mul] at hh
  have incl' : unionFiber G F τ H ⊆ {y : Fiber.Point ι | y.1≤configurationBound G τ} := by
    rintro _ ⟨A,_,S,hs,_,rfl⟩
    exact label_anchor_cap hG hτ A hs
  have hP : P.1≤configurationBound G τ:=convexHull_min incl' cset h
  exact (sub_le_self _ (Gram.loss_nonneg hH.inv.posSemidef _)).trans hP

theorem label_selector {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) {τ ε : ℝ} (hτ : 0<τ) (hε : 0<ε) :
    ∃ (w : Matrix ι ι ℝ→(ι→ℝ)) (R : Matrix ι ι ℝ→ℝ), Measurable w ∧ Measurable R ∧
      (∀H,0≤R H) ∧ (∀H P,P∈unionFiber G F τ H→Fiber.loss H P (w H)≤R H) ∧
      ∀H,(unionFiber G F τ H).Nonempty→R H≤max 0 (sSup (Fiber.value H '' convexHull ℝ (unionFiber G F τ H)))+ε := by
  apply Fiber.measurable_minimax _ (compact_union_fiber hG F hτ) (union_fiber_graph G F hτ) _ hε
  rintro H ⟨_,_,_,S,⟨T,ht,hs,_⟩,rfl,_⟩
  have hh : S.PosDef:=by simpa only [add_sub_cancel] using ht.add_posSemidef hs
  exact hh.submatrix (Option.some_injective ι)

def labelValues (η : Type*) [Fintype η] (G : Full ι) (F : Finset (Finset ι)) (A : Finset ι) (τ : ℝ) (B : Matrix ι ι ℝ) : Set ℝ :=
  insert 0 {z | ∃H : Matrix ι ι ℝ, orbitAccept η (diag G) τ 1 H B ∧
    (unionFiber G {A} τ H).Nonempty ∧ z∈Fiber.value H '' convexHull ℝ (unionFiber G F τ H)}

def labelValue (η : Type*) [Fintype η] (G : Full ι) (F : Finset (Finset ι)) (A : Finset ι) (τ : ℝ) (B : Matrix ι ι ℝ) :=
  sSup (labelValues η G F A τ B)

omit [DecidableEq η] in
theorem label_values_bound {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (A : Finset ι)
    {τ : ℝ} (hτ : 0<τ) (B : Matrix ι ι ℝ) :
    configurationBound G τ∈upperBounds (labelValues η G F A τ B) := by
  intro z hz
  rcases mem_insert_iff.mp hz with rfl|⟨H,_,⟨_,_,_,S,⟨T,ht,hs,_⟩,rfl,_⟩,P,hP,rfl⟩
  · exact (configuration_nonneg hG hτ B).trans (configuration_le_cap hG hτ B)
  · have hh : S.PosDef:=by simpa only [add_sub_cancel] using ht.add_posSemidef hs
    exact label_hull_cap hG F hτ (hh.submatrix (Option.some_injective ι)) hP

omit [DecidableEq η] in
theorem label_nonneg {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (A : Finset ι)
    {τ : ℝ} (hτ : 0<τ) (B : Matrix ι ι ℝ) : 0≤labelValue η G F A τ B :=
  le_csSup ⟨_,label_values_bound hG F A hτ B⟩ (mem_insert ..)

end
end ConfidenceBalls.MultiFace
