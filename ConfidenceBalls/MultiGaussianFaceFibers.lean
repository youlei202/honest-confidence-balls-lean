module

public import ConfidenceBalls.MultiGaussianFaceScalar

/-! Compact measurable fibers in anchor and difference coordinates.
The reliable subsets used by the rule may overlap or contain one another. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Full (ι : Type*) := Matrix (Option ι) (Option ι) ℝ

def incl (I : Finset ι) : Option I→Option ι := Option.map Subtype.val

omit [Fintype ι] [DecidableEq ι] in
theorem incl_injective (I : Finset ι) : Function.Injective (incl I) := Option.map_injective Subtype.val_injective

def diag (S : Full ι) : Matrix ι ι ℝ := S.submatrix some some

def pt (S : Full ι) : Fiber.Point ι := (S none none,fun j=>S (some j) none)

def extract (S : Full ι) := (diag S,pt S)

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_extract : Continuous (extract : Full ι → _) := by
  unfold extract diag pt
  apply Continuous.prodMk
  · apply continuous_pi;intro i;apply continuous_pi;intro j
    change Continuous (fun S : Full ι=>S (some i) (some j))
    exact (continuous_apply _).comp (continuous_apply _)
  · exact ((continuous_apply _).comp (continuous_apply _)).prodMk
      (continuous_pi fun j=>(continuous_apply _).comp (continuous_apply _))

def fiber (G : Full ι) (F : Finset (Finset ι)) (τ B : ℝ) (H : Matrix ι ι ℝ) : Set (Fiber.Point ι) :=
  {P | ∃ A∈F, ∃ S : Full ι, (∀i,S i i≤B) ∧ jointAccept (incl A) G τ 1 S ∧ diag S=H ∧ pt S=P}

/-- Compactness is proved for the entire graph, so selection is Borel
on the observed diagnostic even at points where the active faces change. -/
theorem compact_graph (G : Full ι) (F : Finset (Finset ι)) {τ : ℝ} (hτ : 0<τ) (B : ℝ) :
    IsCompact {z : Matrix ι ι ℝ × Fiber.Point ι | z.2∈fiber G F τ B z.1} := by
  let branch (A : Finset ι) : Set (Full ι) := {S | (∀i,S i i≤B) ∧ jointAccept (incl A) G τ 1 S}
  have he : {z : Matrix ι ι ℝ × Fiber.Point ι | z.2∈fiber G F τ B z.1}=⋃ A∈F,extract '' branch A := by
    ext z
    constructor
    · rintro ⟨A,hA,S,hb,hc,hd,hp⟩
      exact mem_iUnion.mpr ⟨A,mem_iUnion.mpr ⟨hA,S,⟨hb,hc⟩,Prod.ext hd hp⟩⟩
    · intro hz
      obtain ⟨A,hz⟩:=mem_iUnion.mp hz
      obtain ⟨hA,S,⟨hb,hc⟩,he⟩:=mem_iUnion.mp hz
      exact ⟨A,hA,S,hb,hc,congrArg Prod.fst he,congrArg Prod.snd he⟩
  rw [he]
  exact F.isCompact_biUnion (fun A _=>(compact_joint G (incl A) hτ 1 B).image continuous_extract)

theorem compact_fiber (G : Full ι) (F : Finset (Finset ι)) {τ : ℝ} (hτ : 0<τ) (B : ℝ) (H : Matrix ι ι ℝ) :
    IsCompact (fiber G F τ B H) := by
  let K := {z : Matrix ι ι ℝ × Fiber.Point ι | z.2∈fiber G F τ B z.1}
  have he : fiber G F τ B H=Prod.snd '' (K∩{z | z.1=H}) := by
    ext P
    constructor
    · intro hp;exact ⟨(H,P),⟨hp,rfl⟩,rfl⟩
    · rintro ⟨⟨H',P⟩,⟨hp,rfl⟩,rfl⟩;exact hp
  rw [he]
  exact ((compact_graph G F hτ B).inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

theorem fiber_pd (G : Full ι) (F : Finset (Finset ι)) (τ B : ℝ) (H : Matrix ι ι ℝ)
    (h : (fiber G F τ B H).Nonempty) : H.PosDef := by
  obtain ⟨_,_,_,S,_,⟨T,ht,hs,_⟩,rfl,_⟩:=h
  have hp : S.PosDef := by simpa using PosDef.posSemidef_add hs ht
  exact hp.submatrix (Option.some_injective _)

theorem select (G : Full ι) (F : Finset (Finset ι)) {τ ε : ℝ} (hτ : 0<τ) (hε : 0<ε) (B : ℝ) :
    ∃ (w : Matrix ι ι ℝ → (ι→ℝ)) (R : Matrix ι ι ℝ → ℝ), Measurable w ∧ Measurable R ∧
      (∀ H,0≤R H) ∧ (∀ H P,P∈fiber G F τ B H→Fiber.loss H P (w H)≤R H) ∧
      ∀ H,(fiber G F τ B H).Nonempty →
        R H≤max 0 (sSup (Fiber.value H '' convexHull ℝ (fiber G F τ B H)))+ε :=
  Fiber.measurable_minimax _ (compact_fiber G F hτ B) (compact_graph G F hτ B).isSigmaCompact
    (fiber_pd G F τ B) hε

def design (G : Full ι) (I : Finset ι) : Full I := G.submatrix (incl I) (incl I)

def localFaces (F : Finset (Finset ι)) (I : Finset ι) : Finset (Finset I) :=
  Finset.univ.filter (fun A=>A.image Subtype.val ∈F)

def localFace (I J : Finset ι) : Finset I := Finset.univ.filter (fun i=>(i:ι)∈J)

omit [Fintype ι] in
theorem localFace_image {A I : Finset ι} (h : A⊆I) : (localFace I A).image Subtype.val=A := by
  ext j
  constructor
  · intro hj;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
    simpa [localFace] using hi
  · intro hj
    exact Finset.mem_image.mpr ⟨⟨j,h hj⟩,by simp [localFace,hj],rfl⟩

omit [Fintype ι] in
theorem mem_localFaces {A I : Finset ι} {F : Finset (Finset ι)} (hA : A∈F) (hAI : A⊆I) :
    localFace I A∈localFaces F I := by simp [localFaces,localFace_image hAI,hA]

end
end ConfidenceBalls.MultiFace
