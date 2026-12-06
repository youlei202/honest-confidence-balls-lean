module

public import ConfidenceBalls.GaussianLabelRegimes
public import Mathlib.Analysis.Convex.Join

/-! The two-label union game equals the maximum of the single-face
radius and the program over one Gram from each label and one mixture
weight. The optimizer uses the Schur loss in anchor-difference coordinates. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

abbrev RegistryGram:=Matrix (Fin 2) (Fin 2) ℝ

def oneValues (G : Full (Fin 2)) (τ b : ℝ) (i : Fin 2) : Set ℝ :=
  {z | ∃ S : Full (Fin 2), jointAccept (incl (freeFace i)) G τ 1 S ∧
    rankRate (Fin 2) τ (MultiFace.diag G) (registry i) b (MultiFace.diag S)≤1 ∧
    Fiber.value (MultiFace.diag S) (pt S)=z}

def mixedValues (G : Full (Fin 2)) (τ b : ℝ) (i j : Fin 2) : Set ℝ :=
  {z | ∃ (H : RegistryGram) (S V : Full (Fin 2)) (a : ℝ),rankRate (Fin 2) τ (MultiFace.diag G) (registry i) b H≤1 ∧
    jointAccept (incl (freeFace i)) G τ 1 S ∧ jointAccept (incl (freeFace j)) G τ 1 V ∧
    MultiFace.diag S=H ∧ MultiFace.diag V=H ∧ 0≤a ∧ a≤1 ∧ Fiber.value H (a•pt S+(1-a)•pt V)=z}

def oneProgram (G : Full (Fin 2)) (τ b : ℝ) (i : Fin 2) := sSup (insert 0 (oneValues G τ b i))

/-- The extra zero gives a real-valued representative for the empty mixed
program. It has no effect after taking the maximum with the single-face value. -/
def mixedProgram (G : Full (Fin 2)) (τ b : ℝ) (i j : Fin 2) := sSup (insert 0 (mixedValues G τ b i j))

theorem face_convex (G : Full (Fin 2)) {τ : ℝ} (hτ : 0<τ) (A : Finset (Fin 2)) (H : RegistryGram) :
    Convex ℝ (unionFiber G {A} τ H) := by
  rintro P ⟨J,hJ,S,hs,hd,rfl⟩ Q ⟨K,hK,T,ht,he,rfl⟩ a b ha hb hab
  rw [Finset.mem_singleton.mp hJ] at hs
  rw [Finset.mem_singleton.mp hK] at ht
  refine ⟨A,Finset.mem_singleton_self _,a•S+b•T,convex_joint _ _ hτ _ hs ht ha hb hab,?_,rfl⟩
  change a•MultiFace.diag S+b•MultiFace.diag T=H
  rw [hd,he,← add_smul,hab,one_smul]

private theorem face_pos {G S : Full (Fin 2)} (A : Finset (Fin 2)) {τ z : ℝ} (h : jointAccept (incl A) G τ z S) :
    (MultiFace.diag S).PosDef := by
  obtain ⟨T,ht,hs,_⟩:=h
  have hh : S.PosDef:=by simpa only [add_sub_cancel] using ht.add_posSemidef hs
  exact hh.submatrix (Option.some_injective _)

variable {η : Type*} [Fintype η] [DecidableEq η]

theorem one_values (u : η) {G : Full (Fin 2)} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (i : Fin 2) :
    labelValues η G {freeFace i} (freeFace i) τ (spike b (registry i))=insert 0 (oneValues G τ b i) := by
  apply congrArg (insert 0)
  ext z
  constructor
  · rintro ⟨H,hn,_,P,hP,hval⟩
    rw [(face_convex G hτ _ H).convexHull_eq] at hP
    obtain ⟨J,hJ,S,hS,rfl,rfl⟩:=hP
    rw [Finset.mem_singleton.mp hJ] at hS
    exact ⟨S,hS,(rank_accept_canonical u (0:Fin 2) (hG.submatrix (Option.some_injective _)) (face_pos _ hS) hτ hb _).mp hn,hval⟩
  · rintro ⟨S,hS,hN,hval⟩
    have hm : pt S∈unionFiber G {freeFace i} τ (MultiFace.diag S):=⟨_,Finset.mem_singleton_self _,S,hS,rfl,rfl⟩
    exact ⟨_,(rank_accept_canonical u (0:Fin 2) (hG.submatrix (Option.some_injective _)) (face_pos _ hS) hτ hb _).mpr hN,⟨_,hm⟩,
      _,subset_convexHull ℝ _ hm,hval⟩

theorem two_values (u : η) {G : Full (Fin 2)} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (i j : Fin 2) :
    labelValues η G (twoFaces i j) (freeFace i) τ (spike b (registry i))=insert 0 (oneValues G τ b i∪mixedValues G τ b i j) := by
  apply congrArg (insert 0)
  ext z
  constructor
  · rintro ⟨H,hn,ht,P,hP,hval⟩
    have hH:=nominal_posdef hn
    have hN:=(rank_accept_canonical u (0:Fin 2) (hG.submatrix (Option.some_injective _)) hH hτ hb _).mp hn
    rw [union_two] at hP
    by_cases hcomp : (unionFiber G {freeFace j} τ H).Nonempty
    · rw [(face_convex G hτ _ H).convexHull_union (face_convex G hτ _ H) ht hcomp] at hP
      obtain ⟨P₁,⟨I,hI,S,hS,he,rfl⟩,P₂,⟨J,hJ,V,hV,hf,rfl⟩,a,c,ha,hc,hab,rfl⟩:=mem_convexJoin.mp hP
      rw [Finset.mem_singleton.mp hI] at hS
      rw [Finset.mem_singleton.mp hJ] at hV
      exact Or.inr ⟨H,S,V,a,hN,hS,hV,he,hf,ha,by linarith,by rwa [show 1-a=c by linarith]⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hcomp,union_empty,(face_convex G hτ _ H).convexHull_eq] at hP
      obtain ⟨I,hI,S,hS,rfl,rfl⟩:=hP
      rw [Finset.mem_singleton.mp hI] at hS
      exact Or.inl ⟨S,hS,hN,hval⟩
  · rintro (⟨S,hS,hN,hval⟩|⟨H,S,V,a,hN,hS,hV,he,hf,ha,hb',hval⟩)
    · have hp : pt S∈unionFiber G {freeFace i} τ (MultiFace.diag S):=⟨_,Finset.mem_singleton_self _,S,hS,rfl,rfl⟩
      refine ⟨_,(rank_accept_canonical u (0:Fin 2) (hG.submatrix (Option.some_injective _)) (face_pos _ hS) hτ hb _).mpr hN,⟨_,hp⟩,_,?_,hval⟩
      rw [union_two];exact subset_convexHull ℝ _ (Or.inl hp)
    · have hH : H.PosDef:=he ▸ face_pos _ hS
      have hp : pt S∈unionFiber G {freeFace i} τ H:=⟨_,Finset.mem_singleton_self _,S,hS,he,rfl⟩
      have hq : pt V∈unionFiber G {freeFace j} τ H:=⟨_,Finset.mem_singleton_self _,V,hV,hf,rfl⟩
      refine ⟨_,(rank_accept_canonical u (0:Fin 2) (hG.submatrix (Option.some_injective _)) hH hτ hb _).mpr hN,⟨_,hp⟩,_,?_,hval⟩
      rw [union_two]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Or.inl hp)) (subset_convexHull ℝ _ (Or.inr hq)) ha (sub_nonneg.mpr hb') (by ring)

theorem two_value_formula (u : η) {G : Full (Fin 2)} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (i j : Fin 2) :
    labelValue η G (twoFaces i j) (freeFace i) τ (spike b (registry i))=max (oneProgram G τ b i) (mixedProgram G τ b i j) := by
  let X:=insert 0 (oneValues G τ b i)
  let Y:=insert 0 (mixedValues G τ b i j)
  have he : labelValues η G (twoFaces i j) (freeFace i) τ (spike b (registry i))=X∪Y := by
    rw [two_values u hG hτ hb];ext z;simp [X,Y,or_left_comm,or_comm]
  have ba : BddAbove (X∪Y):=he ▸ ⟨_,label_values_bound hG (twoFaces i j) (freeFace i) hτ _⟩
  have hnX : X.Nonempty:=insert_nonempty ..
  have hnY : Y.Nonempty:=insert_nonempty ..
  change sSup _=max (sSup X) (sSup Y)
  rw [he]
  exact csSup_union (ba.mono subset_union_left) hnX (ba.mono subset_union_right) hnY

end
end ConfidenceBalls.Contact
