module

public import ConfidenceBalls.GaussianStrictFace

/-! Every strict common diagnostic in the actual finite-label model
imposes its full convex-mixture value on arbitrary feasible Gaussian
balls. Nominal and coverage face constraints are the ones in the paper. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι Jd : Type*} [Fintype ι] [DecidableEq ι] [Fintype Jd]

theorem strict_posDef {γ : Type*} [Fintype γ] [DecidableEq γ] (f : γ→ι) {G S : Matrix ι ι ℝ} {a : ℝ}
    (h : strictFace f G a S) : S.PosDef := by
  obtain ⟨T,ht,hs,_⟩:=h
  have hh:=ht.add_posSemidef hs
  rwa [add_sub_cancel] at hh

def clean (ρ : Type*) (J : Finset ι) : Set (Matrix ρ ι ℝ) :=
  {b | ∀r j,j∈J→b r j=0}

def unionClean (ρ : Type*) (F : Finset (Finset ι)) : Set (Matrix ρ ι ℝ) :=
  {b | ∃A∈F,b∈clean ρ A}

set_option maxHeartbeats 550000 in
theorem strict_faces_lower (d : ℕ→ℕ) [∀n,NeZero (d n)] (hd : Tendsto (fun n => (d n:ℝ)) atTop atTop)
    {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (J : Finset ι) (hJ : ∃A∈F,A⊆J)
    (r : ℕ→ℝ) (hr : ∀n,0≤r n) (δ : ℕ→ℝ≥0∞) (hδ : ∀n,0<δ n) (a : ℝ)
    (hbudget : ∀ᶠ n in atTop,δ n≤SingleLower.ee (-a*(d n:ℝ)))
    (hfeas : ∀n, Experiment.feasible (model (σ := Fin (d n)) G) Prod.fst (coverage F) (nominal J)
      (ENNReal.ofReal (r n)) (δ n))
    (H : Matrix ι ι ℝ) (hdiag : strictFace (Subtype.val : J→ι) (diag G) a H)
    (Ds : Jd→Full ι) (Fj : Jd→Finset ι) (hfam : ∀j,Fj j∈F)
    (hjoint : ∀ j,strictFace (incl (Fj j)) G a (Ds j)) (he : ∀j,diag (Ds j)=H)
    (p : Jd→ℝ) (hp : ∀ j,0≤p j) (h1 : ∑j,p j=1) {c : ℝ} (hc : ∀ᶠ n in atTop,r n^2≤(d n:ℝ)*c) :
    Fiber.value H (∑j,p j • pt (Ds j))≤c := by
  obtain ⟨A₀,h₀,hsub⟩:=hJ
  let U (n : ℕ) := unionClean (Fin (d n)) F
  let N (n : ℕ) := clean (Fin (d n)) J
  have hu n : (U n).Nonempty := ⟨0,A₀,h₀,fun _ _ _=>rfl⟩
  have hn n : N n⊆U n := fun b hb=>⟨A₀,h₀,fun i j h=>hb i j (hsub h)⟩
  have hfe n := anchor_feasible hG.posSemidef (U n) (N n) (hfeas n)
  have hDG : (diag G).PosDef := hG.submatrix (Option.some_injective ι)
  have hH := strict_posDef _ hdiag
  obtain ⟨D,Y,M,hd0,hy,hcost,hM⟩ := nominal_factor hDG (Subtype.val : J→ι) Subtype.val_injective hdiag
  have hnom n (b : Matrix (Fin (d n)) ι ℝ) (hb : empirical b=Mᵀ*M) : b∈N n := by
    have hh := empirical_eq_forces_contrast (selectRows (Subtype.val : J→ι)) b M hM hb
    intro i j hj
    exact (select_columns_iff _ _).mp hh i ⟨j,hj⟩
  let v (j : Jd) := Fiber.value H (pt (Ds j))
  let V (j : Jd) := residualBlock (v j)
  let w (j : Jd) := H⁻¹ *ᵥ (pt (Ds j)).2
  have hDS j := (strict_posDef _ (hjoint j)).posSemidef
  have hV j : (V j).PosSemidef := residual_psd_at_gram (hDS j) hH (he j)
  have hR j : regressionCov (V j) H (regressionWeight (w j))=pullStudy (Ds j) :=
    regression_at_gram (hDS j) hH (he j)
  choose T hT hST hC using hjoint
  let A (j : Jd) := faceRead (incl (Fj j))
  have hs j : (regressionCov (V j) H (regressionWeight (w j))-pullStudy (T j)).PosSemidef := by
    rw [hR]
    exact (hST j).submatrix _
  have hA j : (A j*pullStudy G*(A j)ᵀ).PosDef := by
    dsimp only [A]
    rw [faceRead_block]
    exact hG.submatrix (incl_injective _)
  have hcost' j : divergence (pullStudy G) (pullStudy (T j))+((A j*pullStudy G*(A j)ᵀ)⁻¹*
      (A j*(regressionCov (V j) H (regressionWeight (w j))-pullStudy (T j))*(A j)ᵀ)).trace/2<a := by
    dsimp only [A]
    rw [hR,show pullStudy (Ds j)-pullStudy (T j)=pullStudy (Ds j-T j) from rfl,faceRead_block,faceRead_block]
    have heq : divergence (pullStudy G) (pullStudy (T j))=divergence G (T j) := divergence_relabel hG (hT j) (studyIndex ι)
    rw [heq]
    exact hC j
  have halt j n (m : Matrix (Fin (d n)) (Col ι) ℝ) (hm : m*(A j)ᵀ=0) :
      atAnchor m ∧ Matrix.of (columns Sum.inr m)∈U n := by
    have hh := (faceRead_zero (incl (Fj j)) m).mp hm
    exact ⟨fun i=>hh i none,Fj j,hfam j,fun i t ht=>hh i (some ⟨t,ht⟩)⟩
  have hh := honest_orbit_lower d hd (hG.submatrix (studyIndex ι).injective) U N hu hn r hr δ hδ a hbudget hfe
    hH.posSemidef hd0 Y M (fun _=>M) tendsto_const_nhds hy hcost hnom V hV w (fun j=>pullStudy (T j))
    (fun j=>(hT j).submatrix (studyIndex ι).injective) hs (fun j=>Option (Fj j)) A hA hcost' halt p hp h1 hc
  change separation H p (fun j=>Fiber.value H (pt (Ds j))) (fun j=>H⁻¹ *ᵥ (pt (Ds j)).2)≤c at hh
  rwa [separation_at_gram hH] at hh

end
end ConfidenceBalls.MultiFace
