module

public import ConfidenceBalls.RawUnknownRates
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Reconstruction of disjoint independent blocks by reindexing one iid
sample. The index maps depend only on block sizes. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

/-- Currying independent coordinates is precisely independent sampling
of the inner groups. -/
theorem iid_curry {I J Y : Type*} [Fintype I] [Fintype J] [MeasurableSpace Y]
    (P : Measure Y) [IsProbabilityMeasure P] :
    MeasurePreserving (MeasurableEquiv.curry I J Y) (Measure.pi (fun _ : I×J => P))
      (Measure.pi (fun _ : I => Measure.pi (fun _ : J => P))) := by
  let e := MeasurableEquiv.curry I J Y
  have H : MeasurePreserving e.symm (Measure.pi (fun _ : I => Measure.pi (fun _ : J => P)))
      (Measure.pi (fun _ : I×J => P)) := by
    refine ⟨e.symm.measurable,(Measure.pi_eq (fun s hs => ?_)).symm⟩
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    have he : e.symm ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun i => Set.univ.pi (fun j => s (i,j))) := by
      ext z
      simp only [Set.mem_preimage,Set.mem_univ_pi]
      exact ⟨fun h i j => h (i,j),fun h ⟨i,j⟩ => h i j⟩
    rw [he,Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun z : I×J => P (s z))).symm
  exact H.symm

/-- A plan reads a fixed number of original rows. Its distributional
identity holds for every row law, using the same measurable read function. -/
structure RowPlan (Y X : Type*) [MeasurableSpace Y] [MeasurableSpace X] (n : ℕ) (Q : Measure Y→Measure X) where
  read : (Fin n→Y)→X
  distribution : ∀ (P : Measure Y) [IsProbabilityMeasure P], MeasurePreserving read (Measure.pi (fun _ : Fin n => P)) (Q P)
  measurable : Measurable read

namespace RowPlan

def rows {Y : Type*} [MeasurableSpace Y] (n : ℕ) :
    RowPlan Y (Fin n→Y) n (fun P => Measure.pi (fun _ : Fin n => P)) :=
  ⟨id,fun _ _ => MeasurePreserving.id _,measurable_id⟩

def rowPair {Y : Type*} [MeasurableSpace Y] : RowPlan Y (Y×Y) 2 (fun P => P.prod P) :=
  ⟨MeasurableEquiv.finTwoArrow,fun P _ => measurePreserving_finTwoArrow P,MeasurableEquiv.finTwoArrow.measurable⟩

def reindex {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X] {n m : ℕ} {Q : Measure Y→Measure X}
    (T : RowPlan Y X n Q) (h : n=m) : RowPlan Y X m Q := h ▸ T

def together {Y X Z : Type*} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]
    {n m : ℕ} {Q : Measure Y→Measure X} {R : Measure Y→Measure Z}
    (T : RowPlan Y X n Q) (U : RowPlan Y Z m R) : RowPlan Y (X×Z) (n+m) (fun P => (Q P).prod (R P)) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n⊕Fin m => Y) finSumFinEquiv.symm
  let F := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n⊕Fin m => Y)
  let a := Prod.map T.read U.read ∘ F ∘ E
  refine ⟨a,?_,(T.measurable.prodMap U.measurable).comp (F.measurable.comp E.measurable)⟩
  intro P _
  have HE := measurePreserving_piCongrLeft (fun _ : Fin n⊕Fin m => P) finSumFinEquiv.symm
  have HF := measurePreserving_sumPiEquivProdPi (fun _ : Fin n⊕Fin m => P)
  have hQ : IsProbabilityMeasure (Q P) := by rw [← (T.distribution P).map_eq];exact (Measure.isProbabilityMeasure_map_iff T.measurable.aemeasurable).mpr inferInstance
  have hR : IsProbabilityMeasure (R P) := by rw [← (U.distribution P).map_eq];exact (Measure.isProbabilityMeasure_map_iff U.measurable.aemeasurable).mpr inferInstance
  exact ((T.distribution P).prod (U.distribution P)).comp (HF.comp HE)

def groups {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X] {n : ℕ} {Q : Measure Y→Measure X}
    (T : RowPlan Y X n Q) (k : ℕ) : RowPlan Y (Fin k→X) (k*n) (fun P => Measure.pi (fun _ : Fin k => Q P)) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin k×Fin n => Y) finProdFinEquiv.symm
  let F := MeasurableEquiv.curry (Fin k) (Fin n) Y
  let a (x : Fin k→Fin n→Y) (i : Fin k) := T.read (x i)
  have ha : Measurable a := Measurable.of_eval (fun i => T.measurable.comp (measurable_pi_apply i))
  refine ⟨a ∘ F ∘ E,?_,ha.comp (F.measurable.comp E.measurable)⟩
  intro P _
  have HE := measurePreserving_piCongrLeft (fun _ : Fin k×Fin n => P) finProdFinEquiv.symm
  have HF := iid_curry (I := Fin k) (J := Fin n) P
  have hQ : IsProbabilityMeasure (Q P) := by rw [← (T.distribution P).map_eq];exact (Measure.isProbabilityMeasure_map_iff T.measurable.aemeasurable).mpr inferInstance
  exact (measurePreserving_pi _ _ (fun _ : Fin k => T.distribution P)).comp (HF.comp HE)

def shape {Y : Type*} [MeasurableSpace Y] (β C T L : ℝ) :
    let m := covLength β C T
    let k := covBlocks L
    RowPlan Y (Fin (2*k+1)→Fin m→Y×Y) (covRows β C T L) (fun P => pilotLaw (P.prod P) m k) := by
  let k := covBlocks L
  let m := covLength β C T
  exact ((((rowPair (Y := Y)).groups m).groups (2*k+1))).reindex (by dsimp [covRows,k,m];ring)

def center {Y : Type*} [MeasurableSpace Y] (d : ℕ) (L : ℝ) :
    let m := centerLength d
    let k := centerBlocks d L
    RowPlan Y (Fin (2*k+1)→Fin m→Y) (centerRows d L) (fun P => pilotLaw P m k) :=
  (rows (centerLength d)).groups (2*centerBlocks d L+1)

end RowPlan
end
end ConfidenceBalls.Raw
