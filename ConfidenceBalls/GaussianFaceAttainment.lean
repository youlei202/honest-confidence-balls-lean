module

public import ConfidenceBalls.GaussianFaceEmpty
public import ConfidenceBalls.FiberCompactHull

/-! Compactness and attainment of the unrestricted common-diagnostic
program, including at the boundary of the admissible region. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def admittedValues (G : Full ι) (F : Finset (Finset ι)) (J : Finset ι) (τ cut : ℝ) : Set ℝ :=
  {z | ∃ (I : Finset ι) (H : Matrix I I ℝ),admissible G I J τ cut H ∧
       z∈Fiber.value H '' convexHull ℝ (unionFiber (design G I) (localFaces F I) τ H)}

private theorem value_continuous_at {x : Matrix ι ι ℝ × Fiber.Point ι} (hx : x.1.PosDef) :
    ContinuousAt (fun z : Matrix ι ι ℝ × Fiber.Point ι=>Fiber.value z.1 z.2) x := by
  have hi:=continuousAt_matrix_inv x.1 (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hx.det_pos.ne')
  have hf : Continuous (fun z : Matrix ι ι ℝ × (ι→ℝ)=>Gram.loss z.1 z.2) := by
    unfold Gram.loss Matrix.mulVec dotProduct;fun_prop
  exact continuous_snd.fst.continuousAt.sub (hf.continuousAt.comp
    ((hi.comp continuous_fst.continuousAt).prodMk continuous_snd.snd.continuousAt))

theorem compact_admitted {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (J : Finset ι)
    {τ cut : ℝ} (hτ : 0<τ) : IsCompact (admittedValues G F J τ cut) := by
  classical
  obtain ⟨cap,hcap⟩:=exists_safeCut τ (hG.diag_pos (i := none))
  let B:=max cap cut
  let V (I : Finset ι) : Set ℝ := {z | ∃H,admissible G I J τ cut H ∧
    z∈Fiber.value H '' convexHull ℝ (unionFiber (design G I) (localFaces F I) τ H)}
  have branch (I : Finset ι) : IsCompact (V I) := by
    by_cases hI : J⊆I
    · let Z:=design G I
      have hZ : Z.PosDef:=hG.submatrix (incl_injective I)
      let Fs:=localFaces F I
      let K:= {z : Matrix I I ℝ × Fiber.Point I | z.2∈convexHull ℝ (fiber Z Fs τ B z.1)}
      let D:={H : Matrix I I ℝ | (∀i,H i i≤cut) ∧ jointAccept (fun j : localFace I J=>j.val) (diag Z) τ 1 H}
      let T:=K ∩ Prod.fst ⁻¹' D
      have hk : IsCompact K := Fiber.compact_convex_graph (compact_graph Z Fs hτ B)
      have hd : IsCompact D := compact_joint _ _ hτ _ _
      have hT : IsCompact T := hk.inter_right (hd.isClosed.preimage continuous_fst)
      have hf : ContinuousOn (fun z : Matrix I I ℝ × Fiber.Point I=>Fiber.value z.1 z.2) T := by
        intro z hz
        have hn : (convexHull ℝ (fiber Z Fs τ B z.1)).Nonempty := ⟨z.2,hz.1⟩
        exact (value_continuous_at (fiber_pd Z Fs τ B z.1 (convexHull_nonempty_iff.mp hn))).continuousWithinAt
      have eqV : V I=(fun z : Matrix I I ℝ × Fiber.Point I=>Fiber.value z.1 z.2) '' T := by
        ext u
        constructor
        · rintro ⟨H,had,P,hP,rfl⟩
          refine ⟨(H,P),⟨?_,had.2⟩,rfl⟩
          change P∈convexHull ℝ (fiber Z Fs τ (max cap cut) H)
          rw [fiber_eq_union hZ Fs hτ hcap H had.2.1]
          exact hP
        · rintro ⟨⟨H,P⟩,⟨hP,hD⟩,rfl⟩
          refine ⟨H,⟨hI,hD⟩,P,?_,rfl⟩
          change P∈convexHull ℝ (fiber Z Fs τ (max cap cut) H) at hP
          rwa [fiber_eq_union hZ Fs hτ hcap H hD.1] at hP
      rw [eqV];exact hT.image_of_continuousOn hf
    · have he : V I=∅ := eq_empty_iff_forall_notMem.mpr (fun _ ⟨_,h,_⟩=>hI h.1)
      rw [he];exact isCompact_empty
  have eqU : admittedValues G F J τ cut=⋃ I : Finset ι,V I := by
    ext z;exact ⟨fun ⟨I,h⟩=>mem_iUnion.mpr ⟨I,h⟩,fun h=>mem_iUnion.mp h⟩
  rw [eqU]
  exact isCompact_iUnion branch

end
end ConfidenceBalls.MultiFace
