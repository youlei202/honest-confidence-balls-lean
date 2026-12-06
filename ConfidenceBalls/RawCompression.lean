module

public import ConfidenceBalls.RawRowSplit
public import ConfidenceBalls.LowerReconstruction

/-! A single Markov kernel on the original iid rows implements a seeded
statistic chosen using the observable countable shape code. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

def seededRead {X S Y : Type*} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Y]
    (seed : Measure S) (f : X×S→Y) (hf : Measurable f) : Kernel X Y :=
  Kernel.deterministic f hf ∘ₖ (Kernel.id ×ₖ Kernel.const X seed)

instance {X S Y : Type*} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Y]
    (seed : Measure S) [IsProbabilityMeasure seed] (f : X×S→Y) (hf : Measurable f) : IsMarkovKernel (seededRead seed f hf) := by
  unfold seededRead;infer_instance

theorem seededRead_law {X S Y : Type*} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (seed : Measure S) [IsProbabilityMeasure seed] (f : X×S→Y) (hf : Measurable f) :
    seededRead seed f hf ∘ₘ P=(P.prod seed).map f := by
  rw [seededRead,← Measure.comp_assoc,Measure.deterministic_comp_eq_map,← Measure.compProd_eq_comp_prod,Measure.compProd_const]

theorem code_and_read {W B Y : Type*} [MeasurableSpace W] [MeasurableSpace B] [MeasurableSpace Y]
    (P : Measure W) [IsProbabilityMeasure P] (Q : Measure B) [IsProbabilityMeasure Q]
    (code : W→ShapeCode) (hc : Measurable code) (f : ShapeCode→B→Y) (hf : ∀j,Measurable (f j)) :
    MeasurePreserving (fun z : W×B => (code z.1,f (code z.1) z.2)) (P.prod Q)
      ((P.map code) ⊗ₘ codeKernel (fun j => Q.map (f j))) := by
  let g (z : W×B) := (code z.1,f (code z.1) z.2)
  have hg' : Measurable (fun z : ShapeCode×B => f z.1 z.2) := measurable_from_prod_countable_right hf
  have hc' : Measurable (fun z : W×B => (code z.1,z.2)) := (hc.comp measurable_fst).prodMk measurable_snd
  have hg : Measurable g := (hc.comp measurable_fst).prodMk (hg'.comp hc')
  let κ := codeKernel (fun j => Q.map (f j))
  let _ : IsMarkovKernel κ := ⟨fun j => (Measure.isProbabilityMeasure_map_iff (hf j).aemeasurable).mpr inferInstance⟩
  let _ : IsProbabilityMeasure (P.map code) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  refine ⟨hg,?_⟩
  ext E hE
  change (P.prod Q).map g E=((P.map code) ⊗ₘ κ) E
  rw [Measure.map_apply hg hE,Measure.prod_apply (hE.preimage hg),Measure.compProd_apply hE,lintegral_map (measurable_of_countable _) hc]
  apply lintegral_congr
  intro z
  change Q ((fun x => (code z,f (code z) x)) ⁻¹' E)=(Q.map (f (code z))) (Prod.mk (code z) ⁻¹' E)
  have hs : MeasurableSet (Prod.mk (code z) ⁻¹' E) := hE.preimage measurable_prodMk_left
  rw [Measure.map_apply (hf (code z)) hs]
  rfl

theorem RowPlan.code_kernel {X W B S Y : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace B] [MeasurableSpace S] [MeasurableSpace Y]
    {nw nb : ℕ} {P₁ : Measure X→Measure W} {P₂ : Measure X→Measure B} (W₀ : RowPlan X W nw P₁) (B₀ : RowPlan X B nb P₂)
    (seed : Measure S) [IsProbabilityMeasure seed] (code : W→ShapeCode) (hc : Measurable code)
    (f : ShapeCode→B×S→Y) (hf : ∀j,Measurable (f j)) :
    ∃ κ : Kernel (Fin (nw+nb)→X) (ShapeCode×Y), IsMarkovKernel κ ∧ ∀(P : Measure X) [IsProbabilityMeasure P],
      κ ∘ₘ Measure.pi (fun _ : Fin (nw+nb) => P)=
        ((P₁ P).map code) ⊗ₘ codeKernel (fun j => ((P₂ P).prod seed).map (f j)) := by
  let plan := W₀.together B₀
  let a := (MeasurableEquiv.prodAssoc : (W×B)×S≃ᵐW×(B×S)) ∘ Prod.map plan.read id
  have ha : Measurable a := MeasurableEquiv.prodAssoc.measurable.comp (plan.measurable.prodMap measurable_id)
  let g (z : W×(B×S)) := (code z.1,f (code z.1) z.2)
  have hg' : Measurable (fun z : ShapeCode×(B×S) => f z.1 z.2) := measurable_from_prod_countable_right hf
  have hc' : Measurable (fun z : W×(B×S) => (code z.1,z.2)) := (hc.comp measurable_fst).prodMk measurable_snd
  have hg : Measurable g := (hc.comp measurable_fst).prodMk (hg'.comp hc')
  refine ⟨seededRead seed (g ∘ a) (hg.comp ha),inferInstance,?_⟩
  intro P _
  have h₁ : IsProbabilityMeasure (P₁ P) := by rw [← (W₀.distribution P).map_eq];exact (Measure.isProbabilityMeasure_map_iff W₀.measurable.aemeasurable).mpr inferInstance
  have h₂ : IsProbabilityMeasure (P₂ P) := by rw [← (B₀.distribution P).map_eq];exact (Measure.isProbabilityMeasure_map_iff B₀.measurable.aemeasurable).mpr inferInstance
  have Hp := ((measurePreserving_prodAssoc (P₁ P) (P₂ P) seed).comp ((plan.distribution P).prod (MeasurePreserving.id seed)))
  rw [seededRead_law]
  exact ((code_and_read (P₁ P) ((P₂ P).prod seed) code hc f hf).comp Hp).map_eq

end
end ConfidenceBalls.Raw
