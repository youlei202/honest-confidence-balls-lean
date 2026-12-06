module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.Basic

/-! Convexifying the compact fibers of a compact graph preserves
compactness of the entire graph in finite dimension. Carathéodory
bounds the number of mixture components uniformly over the base point. -/

@[expose] public section

namespace ConfidenceBalls.Fiber

open Set Filter Module

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
  [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]

private abbrev Param (X Y : Type*) (n : ℕ) := X × (Fin n→ℝ) × (Fin n→X×Y)

private def probWeights (n : ℕ) : Set (Fin n→ℝ) := {w | (∀i,0≤w i) ∧ ∑i,w i=1}

private theorem weights_compact (n : ℕ) : IsCompact (probWeights n) := by
  have he : probWeights n=univ.pi (fun _=>Icc (0:ℝ) 1) ∩ {w | ∑i,w i=1} := by
    ext w
    constructor
    · rintro ⟨hp,h1⟩
      exact ⟨fun i _=>⟨hp i,h1 ▸ Finset.single_le_sum (f := w) (fun j _=>hp j) (Finset.mem_univ i)⟩,h1⟩
    · rintro ⟨hw,h1⟩;exact ⟨fun i=>(hw i (mem_univ i)).1,h1⟩
  rw [he]
  exact (isCompact_univ_pi (fun _=>isCompact_Icc)).inter_right (isClosed_eq (by fun_prop) continuous_const)

private def compactDomain (K : Set (X×Y)) (n : ℕ) : Set (Param X Y n) :=
  ((Prod.fst '' K) ×ˢ ((probWeights n) ×ˢ (univ.pi (fun _=>K)))) ∩ {v | ∀i,(v.2.2 i).1=v.1}

private def combine {n : ℕ} (v : Param X Y n) : X × Y := (v.1,∑i,v.2.1 i • (v.2.2 i).2)

omit [FiniteDimensional ℝ Y] [AddCommGroup Y] [Module ℝ Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] in
private theorem domain_compact {K : Set (X×Y)} (hK : IsCompact K) (n : ℕ) :
    IsCompact (compactDomain K n) := by
  apply ((hK.image continuous_fst).prod ((weights_compact n).prod (isCompact_univ_pi (fun _=>hK)))).inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun i=>isClosed_eq (show Continuous (fun v : Param X Y n=>(v.2.2 i).1) by fun_prop) continuous_fst)

omit [FiniteDimensional ℝ Y] [T2Space X] in
private theorem continuous_combine (n : ℕ) : Continuous (combine (X := X) (Y := Y) (n := n)) := by
  unfold combine;fun_prop

theorem compact_convex_graph {K : Set (X×Y)} (hK : IsCompact K) :
    IsCompact {z : X×Y | z.2∈convexHull ℝ {y | (z.1,y)∈K}} := by
  classical
  let B:=Module.finrank ℝ Y+2
  have he : {z : X×Y | z.2∈convexHull ℝ {y | (z.1,y)∈K}} =
      ⋃ n∈Finset.range B, (combine (X := X) (Y := Y) (n := n)) '' compactDomain K n := by
    ext z
    constructor
    · intro hz
      obtain ⟨γ,hγ,ys,w,hys,hind,hw,h1,hy⟩:=eq_pos_convex_span_of_mem_convexHull hz
      let _:=hγ
      have hne : Nonempty γ := by
        by_contra! h
        let _:=h
        simp at h1
      let _:=hne
      let n:=Fintype.card γ
      have hnb : n∈Finset.range B := by
        rw [Finset.mem_range]
        have hle:=(vectorSpan ℝ (range ys)).finrank_le
        have hn:=hind.finrank_vectorSpan_add_one
        dsimp only [n,B];omega
      let e:Fin n ≃ γ:=(Fintype.equivFin γ).symm
      let v : Param X Y n := (z.1,fun i=>w (e i),fun i=>(z.1,ys (e i)))
      have hp : v∈compactDomain K n := by
        refine ⟨⟨⟨(z.1,ys (Classical.choice hne)),hys (mem_range_self _),rfl⟩,?_,?_⟩,fun _=>rfl⟩
        · exact ⟨fun i=>(hw _).le,(e.sum_comp w).trans h1⟩
        · exact fun i _=>hys (mem_range_self (e i))
      have hzv : combine v=z := Prod.ext rfl ((e.sum_comp (fun i=>w i • ys i)).trans hy)
      have hz' : z∈combine '' compactDomain K n := ⟨v,hp,hzv⟩
      exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨hnb,hz'⟩⟩
    · intro hz
      obtain ⟨n,hn⟩:=mem_iUnion.mp hz
      obtain ⟨_,v,hv,rfl⟩:=mem_iUnion.mp hn
      obtain ⟨⟨_,hweights,hpoints⟩,hsame⟩:=hv
      apply mem_convexHull_of_exists_fintype v.2.1 (fun i=>(v.2.2 i).2) hweights.1 hweights.2 _ rfl
      intro i
      have h:=(hpoints i (mem_univ i))
      change (v.1,(v.2.2 i).2)∈K
      rw [← hsame i]
      exact h
  rw [he]
  exact (Finset.range B).isCompact_biUnion (fun n _=>(domain_compact hK n).image (continuous_combine n))

end
end ConfidenceBalls.Fiber
