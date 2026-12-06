module

public import ConfidenceBalls.RawCompression

/-! The two raw procedures are common Markov kernels on the original
unsplit sample. Their output records both the observed code and the
physical statistic, so decisions may depend on the pilot. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

def expAction {d : ℕ} (A : V d→L[ℝ] V d) (N : ℕ) (L : ℝ) (z : (Fin N→V d)×V d) :=
  (1/(N:ℝ)) • ∑i,z.1 i + (√(smoothingVariance (eighth (L/N)):ℝ)/√(N:ℝ)) • A z.2

theorem exp_kernel {d n : ℕ} {S : Type*} (design : S→StudyDesign d) (p₀ : S) (k₀ : Fin d) (β C T L : ℝ)
    (hrows : covRows β C T L≤n) :
    ∃ κ : Kernel (Fin n→V (d*3)) (ShapeCode×V (d*3)),IsMarkovKernel κ ∧ ∀(P : Measure (V (d*3))) [IsProbabilityMeasure P],
      κ ∘ₘ iidLaw P n=pilotCodeLaw P k₀ β C T L ⊗ₘ codeKernel (expByCode design p₀ P n (covRows β C T L) (covError β C T) L) := by
  let r := covRows β C T L
  let N := n-r
  let A j := (selectedFactor design p₀ (covError β C T) j).toContinuousLinearMap
  have hh := (RowPlan.shape (Y := V (d*3)) β C T L).code_kernel (RowPlan.rows N) (stdGaussian (V (d*3)))
    (observedCode k₀ β C T L) (measurable_observedCode ..) (fun j => expAction (A j) N L) (fun _ => by unfold expAction;fun_prop)
  have he : r+N=n := Nat.add_sub_of_le hrows
  obtain ⟨κ,hκ,H⟩ := hh
  let kcast := Kernel.deterministic (fun x : Fin n→V (d*3) => fun i : Fin (r+N) => x (Fin.cast he i)) (by fun_prop)
  refine ⟨κ ∘ₖ kcast,inferInstance,?_⟩
  intro P _
  have hs : kcast ∘ₘ iidLaw P n=iidLaw P (r+N) := by
    rw [Measure.deterministic_comp_eq_map]
    exact (measurePreserving_piCongrLeft (fun _ : Fin (r+N) => P) (finCongr he).symm).map_eq
  rw [← Measure.comp_assoc,hs]
  exact H P

def polyAction {d : ℕ} (A : V d≃L[ℝ] V d) (m k N : ℕ) (T L : ℝ)
    (z : ((Fin (2*k+1)→Fin m→V d)×(Fin N→V d))×V d) :=
  A (clipAverage T N L (centerPilot m k (fun i j => A.symm (z.1.1 i j))) (fun i => A.symm (z.1.2 i),z.2))

attribute [local irreducible] centerPilot blockMedian clipped clipAverage

set_option maxHeartbeats 600000 in
theorem polyAction_law {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] (A : V d≃L[ℝ] V d) (m k N : ℕ) (T L : ℝ) :
    MeasurePreserving (polyAction A m k N T L) (((pilotLaw P m k).prod (iidLaw P N)).prod (stdGaussian (V d))) (physicalPilotClip P A m k N T L) := by
  let Q := P.map A.symm
  have hm := A.symm.continuous.measurable
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (pilotLaw P m k) := by unfold pilotLaw;infer_instance
  let _ : IsProbabilityMeasure (iidLaw P N) := by unfold iidLaw;infer_instance
  let _ : IsProbabilityMeasure (pilotLaw Q m k) := by unfold pilotLaw;infer_instance
  let _ : IsProbabilityMeasure (iidLaw Q N) := by unfold iidLaw;infer_instance
  have hbase : MeasurePreserving A.symm P Q := ⟨hm,rfl⟩
  have hπ := measurePreserving_pi _ _ (fun _ : Fin N => hbase)
  have ha := measurePreserving_pi _ _ (fun _ : Fin m => hbase)
  have hb := measurePreserving_pi _ _ (fun _ : Fin (2*k+1) => ha)
  have ht := (measurePreserving_prodAssoc (pilotLaw Q m k) (iidLaw Q N) (stdGaussian (V d))).comp
    ((hb.prod hπ).prod (MeasurePreserving.id (stdGaussian (V d))))
  let g (z : (Fin (2*k+1)→Fin m→V d)×((Fin N→V d)×V d)) := clipAverage T N L (centerPilot m k z.1) z.2
  let ff (z : (Fin (2*k+1)→Fin m→V d)×((Fin N→V d)×V d)) := (centerPilot m k z.1,z.2)
  have hff : Measurable ff := ((measurable_centerPilot (d := d) m k).comp measurable_fst).prodMk measurable_snd
  have hg : Measurable g := by
    change Measurable ((fun z : V d×((Fin N→V d)×V d) => clipAverage T N L z.1 z.2) ∘ ff)
    exact (measurable_clipAverage T N L).comp hff
  have hmean : MeasurePreserving g ((pilotLaw Q m k).prod ((iidLaw Q N).prod (stdGaussian (V d)))) (pilotClipLaw Q m k N T L) := ⟨hg,rfl⟩
  have hout : MeasurePreserving A (pilotClipLaw Q m k N T L) (physicalPilotClip P A m k N T L) := ⟨A.continuous.measurable,rfl⟩
  exact hout.comp (hmean.comp ht)

theorem poly_kernel {d n : ℕ} {S : Type*} (design : S→StudyDesign d) (p₀ : S) (k₀ : Fin d) (β C T₀ T L : ℝ)
    (hrows : covRows β C T₀ L+centerRows (d*3) L≤n) :
    ∃ κ : Kernel (Fin n→V (d*3)) (ShapeCode×V (d*3)),IsMarkovKernel κ ∧ ∀(P : Measure (V (d*3))) [IsProbabilityMeasure P],
      κ ∘ₘ iidLaw P n=pilotCodeLaw P k₀ β C T₀ L ⊗ₘ codeKernel (polyByCode design p₀ P n (covRows β C T₀ L) (covError β C T₀) T L) := by
  let r := covRows β C T₀ L
  let b := centerRows (d*3) L
  let N := polyMain (d*3) n r L
  let m := centerLength (d*3)
  let k := centerBlocks (d*3) L
  let A := selectedFactor design p₀ (covError β C T₀)
  let main := (RowPlan.center (Y := V (d*3)) (d*3) L).together (RowPlan.rows N)
  have hf (j : ShapeCode) : Measurable (polyAction (A j) m k N T L) :=
    (polyAction_law (stdGaussian (V (d*3))) (A j) m k N T L).measurable
  obtain ⟨κ,hκ,H⟩ := (RowPlan.shape (Y := V (d*3)) β C T₀ L).code_kernel main (stdGaussian (V (d*3)))
    (observedCode k₀ β C T₀ L) (measurable_observedCode ..) (fun j => polyAction (A j) m k N T L) hf
  have he : r+(b+N)=n := by dsimp [r,b,N,polyMain];omega
  let kcast := Kernel.deterministic (fun x : Fin n→V (d*3) => fun i : Fin (r+(b+N)) => x (Fin.cast he i)) (by fun_prop)
  refine ⟨κ ∘ₖ kcast,inferInstance,?_⟩
  intro P _
  have hs : kcast ∘ₘ iidLaw P n=iidLaw P (r+(b+N)) := by
    rw [Measure.deterministic_comp_eq_map]
    exact (measurePreserving_piCongrLeft (fun _ : Fin (r+(b+N)) => P) (finCongr he).symm).map_eq
  rw [← Measure.comp_assoc,hs]
  apply (H P).trans
  congr 1
  apply Kernel.ext
  intro j
  exact (polyAction_law P (A j) m k N T L).map_eq

end
end ConfidenceBalls.Raw
