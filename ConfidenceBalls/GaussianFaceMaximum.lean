module

public import ConfidenceBalls.GaussianFaceAttainment

/-! The maximum is realized by a retained model and a real common
diagnostic. The trusted positive-definite covariance supplies a
nonnegative feasible objective in each admissible full model. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem typical_accept {G : Matrix ι ι ℝ} (hG : G.PosDef) (f : κ→ι) {τ : ℝ} (hτ : 0<τ) :
    jointAccept f G τ 1 (τ•G) := by
  refine ⟨_,hG.smul hτ,by rw [sub_self];exact Matrix.PosSemidef.zero,?_⟩
  simp [cost_scale hG hτ,divergence_self hG]

omit [Fintype ι] in
theorem actual_candidate {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (J : Finset ι) (hJ : ∃A∈F,A⊆J)
    {τ cut : ℝ} (hτ : 0<τ) (hcut : ∀j,Radial.upperRadius τ 0 3*G (some j) (some j)≤cut) :
    ∃ z∈admittedValues G F J τ cut,0≤z := by
  obtain ⟨A,hA,hAJ⟩:=hJ
  let Z:=design G J
  let S:=τ•Z
  let H:=diag S
  have hZ : Z.PosDef:=hG.submatrix (incl_injective J)
  have hS : S.PosDef:=hZ.smul hτ
  have hH : H.PosDef:=hS.submatrix (Option.some_injective J)
  have hDG : (diag Z).PosDef:=hZ.submatrix (Option.some_injective J)
  have hτq : τ≤Radial.upperRadius τ 0 3 := by
    simpa only [add_zero] using (Radial.upper_gt_mean hτ (k := 0) le_rfl (u := 3) (by norm_num)).le
  have had : admissible G J J τ cut H := by
    refine ⟨Subset.rfl,?_,typical_accept hDG _ hτ⟩
    intro i
    exact (mul_le_mul_of_nonneg_right hτq (hG.diag_pos (i := some i.val)).le).trans (hcut i.val)
  have hp : pt S∈unionFiber Z (localFaces F J) τ H :=
    ⟨localFace J A,mem_localFaces hA hAJ,S,typical_accept hZ _ hτ,rfl,rfl⟩
  refine ⟨Fiber.value H (pt S),⟨J,H,had,pt S,subset_convexHull ℝ _ hp,rfl⟩,?_⟩
  rw [← Fiber.attains hH (pt S)]
  rw [show H=diag S from rfl, fiber_loss hS.isHermitian.isSymm]
  exact Gram.loss_nonneg hS.posSemidef _

theorem attained_sharp {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (J : Finset ι) (hJ : ∃A∈F,A⊆J)
    {τ cut : ℝ} (hτ : 0<τ) (hcut : ∀j,Radial.upperRadius τ 0 3*G (some j) (some j)≤cut) :
    IsGreatest (admittedValues G F J τ cut) (sharp G F J τ cut) := by
  let V:=admittedValues G F J τ cut
  obtain ⟨z,hz,h0⟩:=actual_candidate hG F J hJ hτ hcut
  have hm := (compact_admitted hG F J (cut := cut) hτ).isGreatest_sSup ⟨z,hz⟩
  have hnon : 0≤sSup V := h0.trans (hm.2 hz)
  have hmax : IsGreatest (insert (0:ℝ) V) (sSup V) :=
    ⟨mem_insert_of_mem _ hm.1,fun x hx=>by rcases mem_insert_iff.mp hx with rfl|h;exact hnon;exact hm.2 h⟩
  change IsGreatest V (sSup (insert (0:ℝ) V))
  rw [hmax.csSup_eq]
  exact hm

end
end ConfidenceBalls.MultiFace
