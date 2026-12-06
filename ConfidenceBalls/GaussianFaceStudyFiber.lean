module

public import ConfidenceBalls.GaussianFaceStudyBasis
public import ConfidenceBalls.GaussianFaceMaximum

/-! The manuscript's convex hull is taken in the original study Grams.
Its image, with the diagnostic Gram held fixed, is exactly the fiber used
by the statistical proof. No closure or relaxation is needed. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix MultiGaussian

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def studyFiber (G : Full ι) (F : Finset (Finset ι)) (τ : ℝ) (H : Matrix ι ι ℝ) : Set (Full ι) :=
  {S | (∃A∈F, jointAccept (incl A) G τ 1 S) ∧ diag (diffCov S)=H}

def differencePoint : Full ι →ₗ[ℝ] Fiber.Point ι where
  toFun S:=pt (diffCov S)
  map_add' x y:=by simp [pt,diffCov,Matrix.mul_add,Matrix.add_mul];rfl
  map_smul' t x:=by simp [pt,diffCov];rfl

theorem fiber_study_image {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) {τ : ℝ}
    (hτ : 0<τ) (H : Matrix ι ι ℝ) :
    unionFiber (diffCov G) F τ H=differencePoint '' studyFiber G F τ H := by
  ext P
  constructor
  · rintro ⟨A,hA,T,ht,he,rfl⟩
    let S:=sheared 1 T
    have hu : diffCov S=T := undo_sheared 1 T
    have ha : jointAccept (incl A) G τ 1 S := by
      apply (shear_accept_iff (-1) A hG hτ).mp
      change jointAccept (incl A) (diffCov G) τ 1 (diffCov S)
      rwa [hu]
    refine ⟨S,⟨⟨A,hA,ha⟩,by rw [hu,he]⟩,?_⟩
    change pt (diffCov S)=pt T;rw [hu]
  · rintro ⟨S,⟨⟨A,hA,ha⟩,he⟩,rfl⟩
    exact ⟨A,hA,diffCov S,shear_accept (-1) A hG hτ ha,he,rfl⟩

theorem study_hull_properties {G : Full ι} (F : Finset (Finset ι)) (τ : ℝ) (H : Matrix ι ι ℝ)
    {S : Full ι} (h : S∈convexHull ℝ (studyFiber G F τ H)) : S.PosDef ∧ diag (diffCov S)=H := by
  let C:={T : Full ι | T.PosDef ∧ diag (diffCov T)=H}
  have includeFiber : studyFiber G F τ H⊆C := by
    rintro T ⟨⟨A,_,W,hw,ht,_⟩,hd⟩
    exact ⟨by simpa only [add_sub_cancel] using hw.add_posSemidef ht,hd⟩
  apply convexHull_min includeFiber _ h
  rintro T ⟨ht,hd⟩ U ⟨hu,he⟩ a b ha hb hab
  constructor
  · rcases ha.eq_or_lt with rfl|ha'
    · have h1 : b=1 := by simpa using hab
      simpa only [zero_smul,zero_add,h1,one_smul] using hu
    · exact (ht.smul ha').add_posSemidef (hu.posSemidef.smul hb)
  · have eq : diag (diffCov (a•T+b•U))=a•diag (diffCov T)+b•diag (diffCov U) := by
      simp only [diffCov,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
      rfl
    rw [eq,hd,he,← add_smul,hab,one_smul]

theorem study_fiber_values {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) {τ : ℝ}
    (hτ : 0<τ) (H : Matrix ι ι ℝ) :
    Fiber.value H '' convexHull ℝ (unionFiber (diffCov G) F τ H)=
      Gram.value '' convexHull ℝ (studyFiber G F τ H) := by
  rw [fiber_study_image hG F hτ H,← LinearMap.image_convexHull,image_image]
  apply Set.image_congr
  intro S hs
  obtain ⟨hp,hd⟩:=study_hull_properties F τ H hs
  change Fiber.value H (pt (diffCov S))=Gram.value S
  rw [← hd,study_gls hp]

def studyValues (G : Full ι) (F : Finset (Finset ι)) (J : Finset ι) (τ cut : ℝ) : Set ℝ :=
  {z | ∃ (I : Finset ι) (H : Matrix I I ℝ),admissible (diffCov G) I J τ cut H ∧
       z∈Gram.value '' convexHull ℝ (studyFiber (design G I) (localFaces F I) τ H)}

theorem exact_study_values {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (J : Finset ι)
    {τ cut : ℝ} (hτ : 0<τ) : admittedValues (diffCov G) F J τ cut=studyValues G F J τ cut := by
  have branch (I : Finset ι) (H : Matrix I I ℝ) :
      Fiber.value H '' convexHull ℝ (unionFiber (design (diffCov G) I) (localFaces F I) τ H)=
        Gram.value '' convexHull ℝ (studyFiber (design G I) (localFaces F I) τ H) := by
    rw [show design (diffCov G) I=diffCov (design G I) from design_sheared (-1) G I]
    exact study_fiber_values (hG.submatrix (incl_injective I)) _ hτ H
  ext z
  exact ⟨fun ⟨I,H,ha,hv⟩=>⟨I,H,ha,branch I H ▸ hv⟩,
    fun ⟨I,H,ha,hv⟩=>⟨I,H,ha,(branch I H).symm ▸ hv⟩⟩

end
end ConfidenceBalls.MultiFace
