module

public import ConfidenceBalls.ContactGaussianCertificate

/-! Convexity and closed half-space descriptions of the two actual
diagnostic sublevels. A greatest feasible length cannot have a strict
common diagnostic. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

omit [Fintype ι] [DecidableEq ι] in
theorem convex_spd : Convex ℝ {H : Matrix ι ι ℝ | H.PosDef} := by
  intro X hx Y hy a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · have hb' : b=1 := by linarith
    simpa [hb'] using hy
  · exact (Matrix.PosDef.smul hx ha).add_posSemidef (Matrix.PosSemidef.smul (Matrix.PosDef.posSemidef hy) hb)

def rankHalfspaces (η : Type*) [Fintype η] (τ : ℝ) (G : Matrix ι ι ℝ) (e : ι→ℝ) (l : ℝ) :
    Set (Matrix ι ι ℝ × ℝ) :=
  {z | ∀H : Matrix ι ι ℝ, H.PosDef → ∀b≥0,
    let k:=rankRoot τ b G H e
    let A:=normalAt τ b k G H e
    rankRate η τ G e b H+((A*z.1).trace-(A*H).trace)+lengthNormal k G H e*(z.2-b)≤l}

def freeHalfspaces (η : Type*) [Fintype η] (τ : ℝ) (G : Matrix ι ι ℝ) (e : ι→ℝ) (l : ℝ) :
    Set (Matrix ι ι ℝ) :=
  {X | ∀H : Matrix ι ι ℝ, H.PosDef →
    let A:=normalAt τ (freeLength τ G H e) (freeRoot τ G H e) G H e
    freeRate η τ G e H+((A*X).trace-(A*H).trace)≤l}

omit [DecidableEq η] in
theorem closed_rankHalfspaces (τ : ℝ) (G : Matrix ι ι ℝ) (e : ι→ℝ) (l : ℝ) :
    IsClosed (rankHalfspaces η τ G e l) := by
  unfold rankHalfspaces
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _=>isClosed_iInter fun _=>isClosed_iInter fun _=>isClosed_iInter fun _=>
    isClosed_le (by fun_prop) continuous_const

omit [DecidableEq η] in
theorem closed_freeHalfspaces (τ : ℝ) (G : Matrix ι ι ℝ) (e : ι→ℝ) (l : ℝ) :
    IsClosed (freeHalfspaces η τ G e l) := by
  unfold freeHalfspaces
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _=>isClosed_iInter fun _=>isClosed_le (by fun_prop) continuous_const

theorem mem_rankHalfspaces (a : η) {τ b l : ℝ} (hτ : 0<τ) (hb : 0≤b)
    {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef) (e : ι→ℝ) :
    (H,b)∈rankHalfspaces η τ G e l ↔ rankRate η τ G e b H≤l := by
  constructor
  · intro h;simpa using h H hH b hb
  · intro h X hx u hu
    exact (rank_affine_support a hτ hu hG hx e H hH b hb).trans h

theorem mem_freeHalfspaces (a : η) {τ l : ℝ} (hτ : 0<τ)
    {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef) {e : ι→ℝ} (he : e≠0) :
    H∈freeHalfspaces η τ G e l ↔ freeRate η τ G e H≤l := by
  constructor
  · intro h;simpa using h H hH
  · intro h X hx
    exact ((free_affine_support a hτ hG hx he).2 H hH).trans h

theorem rank_convex (a : η) {τ : ℝ} (hτ : 0<τ) {G : Matrix ι ι ℝ} (hG : G.PosDef) (e : ι→ℝ) :
    ConvexOn ℝ ({H : Matrix ι ι ℝ | H.PosDef} ×ˢ Ici 0) (fun p=>rankRate η τ G e p.2 p.1) := by
  have hc:= (convex_spd (ι := ι)).prod (convex_Ici (0:ℝ))
  refine ⟨hc,?_⟩
  intro X hX Y hY x y hx hy hxy
  let Z:=x • X+y • Y
  have hZ:=hc hX hY hx hy hxy
  let A:=normalAt τ Z.2 (rankRoot τ Z.2 G Z.1 e) G Z.1 e
  let β:=lengthNormal (rankRoot τ Z.2 G Z.1 e) G Z.1 e
  have hh (P : Matrix ι ι ℝ × ℝ) (hp : P∈({H : Matrix ι ι ℝ | H.PosDef} ×ˢ Ici 0)) :
      rankRate η τ G e Z.2 Z.1+((A*P.1).trace-(A*Z.1).trace)+β*(P.2-Z.2)≤rankRate η τ G e P.2 P.1 :=
    rank_affine_support a hτ hZ.2 hG hZ.1 e _ hp.1 _ hp.2
  have eqn : (A*Z.1).trace=x*(A*X.1).trace+y*(A*Y.1).trace := by
    change (A*(x • X.1+y • Y.1)).trace=_
    rw [Matrix.mul_add,trace_add,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul];rfl
  have hb : Z.2=x*X.2+y*Y.2 := rfl
  have hx' :=mul_le_mul_of_nonneg_left (hh X hX) hx
  have hy' :=mul_le_mul_of_nonneg_left (hh Y hY) hy
  change rankRate η τ G e Z.2 Z.1≤x*rankRate η τ G e X.2 X.1+y*rankRate η τ G e Y.2 Y.1
  have canc : x*((A*X.1).trace-(A*Z.1).trace+β*(X.2-Z.2))+
      y*((A*Y.1).trace-(A*Z.1).trace+β*(Y.2-Z.2))=0 := by
    linear_combination -eqn - β*hb - ((A*Z.1).trace+β*Z.2)*(hxy)
  nlinarith only [hx',hy',canc,congrArg (fun z=>z*rankRate η τ G e Z.2 Z.1) hxy]

theorem free_convex (a : η) {τ : ℝ} (hτ : 0<τ) {G : Matrix ι ι ℝ} (hG : G.PosDef) {e : ι→ℝ} (he : e≠0) :
    ConvexOn ℝ {H : Matrix ι ι ℝ | H.PosDef} (freeRate η τ G e) := by
  refine ⟨convex_spd,?_⟩
  intro X hX Y hY x y hx hy hxy
  let Z:=x • X+y • Y
  have hZ : Z.PosDef:=(convex_spd (ι := ι)) hX hY hx hy hxy
  let A:=normalAt τ (freeLength τ G Z e) (freeRoot τ G Z e) G Z e
  have hh (P : Matrix ι ι ℝ) (hp : P.PosDef) :
      freeRate η τ G e Z+((A*P).trace-(A*Z).trace)≤freeRate η τ G e P :=
    (free_affine_support a hτ hG hZ he).2 P hp
  have eqn : (A*Z).trace=x*(A*X).trace+y*(A*Y).trace := by
    dsimp only [Z]
    rw [Matrix.mul_add,trace_add,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul];rfl
  change freeRate η τ G e Z≤x*freeRate η τ G e X+y*freeRate η τ G e Y
  nlinarith only [mul_le_mul_of_nonneg_left (hh X hX) hx,mul_le_mul_of_nonneg_left (hh Y hY) hy,
    eqn,congrArg (fun z=>z*(freeRate η τ G e Z-(A*Z).trace)) hxy]

end
end ConfidenceBalls.Contact
