module

public import ConfidenceBalls.ContactMonotoneBound

/-! Continuum interpolation of each of the 32 certified weight cells.
Every free maximizing pair in the active range lies in a fixed box,
regardless of which of the three primal witnesses certifies its cell. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set
open scoped Matrix Topology

noncomputable section

def bestAt (q : ℝ) (S V : M3) : Prop :=
  ∀ S' V',closedFace true S' → closedFace false V' → diagnostic S'=diagnostic V' →
    pairValue S' V' q≤pairValue S V q

def BroadBox (H : M2) : Prop :=
  H 0 0∈Icc (285/100 : ℝ) (305/100) ∧ H 0 1∈Icc (-100/100 : ℝ) (-80/100) ∧ H 1 1∈Icc (316/100 : ℝ) (344/100)

private theorem find_cell {q : ℝ} (hq : q∈Icc (30/100 : ℝ) (62/100)) :
    ∃i : Fin 32,q∈Icc (nodeFraction (endIndex i false)) (nodeFraction (endIndex i true)) := by
  by_cases h : q=62/100
  · exact ⟨31,by rw [h];constructor <;> norm_num [nodeFraction,endIndex]⟩
  let i := ⌊100*q-30⌋₊
  have ha : (i:ℝ)≤100*q-30 := Nat.floor_le (by linarith only [hq.1])
  have hb : 100*q-30<(i:ℝ)+1 := Nat.lt_floor_add_one _
  have hx : i<32 := by exact_mod_cast (show (i:ℝ)<32 by linarith only [ha,lt_of_le_of_ne hq.2 h])
  refine ⟨⟨i,hx⟩,?_⟩
  simp only [nodeFraction,endIndex,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith only [ha,hb]

theorem quadratic_between {A B D l r p : ℝ} (hD : D≤19) (hr : r=l+1/100) (hp : p∈Icc l r)
    (hl : A+B*l-D*l^2+19/40000≤0) (hh : A+B*r-D*r^2+19/40000≤0) : A+B*p-D*p^2≤0 := by
  subst r
  let t := 100*(p-l)
  have ht : 0≤t := by dsimp [t];linarith only [hp.1]
  have htu : 0≤1-t := by dsimp [t];linarith only [hp.2]
  have he : A+B*p-D*p^2=(1-t)*(A+B*l-D*l^2)+t*(A+B*(l+1/100)-D*(l+1/100)^2)+D*((p-l)*(l+1/100-p)) := by
    dsimp [t];ring
  have h₀ : 0≤(p-l)*(l+1/100-p) := mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)
  have h₁ : (p-l)*(l+1/100-p)≤1/40000 := by nlinarith only [sq_nonneg (p-l-1/200)]
  have hb := (mul_le_mul_of_nonneg_right hD h₀).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤19))
  rw [he]
  linarith only [mul_nonpos_of_nonneg_of_nonpos htu hl,mul_nonpos_of_nonneg_of_nonpos ht hh,hb]

theorem best_box {S V : M3} (hs : closedFace true S) (hv : closedFace false V) (same : diagnostic S=diagnostic V)
    {q : ℝ} (hq : q∈Icc (30/100 : ℝ) (62/100)) (best : bestAt q S V) : BroadBox (diagnostic S) := by
  obtain ⟨i,hi⟩ := find_cell hq
  let k := primalIndex i
  have hL : lowerQuadratic k q≤pairValue S V q := (lower_witness k q (by linarith only [hq.1])).trans
    (best (primalS k true) (primalS k false) (primal_face k true) (primal_face k false) (primal_same k))
  obtain ⟨x,y,D,_,_,_,hD,shape⟩ := pair_quadratic hs hv same
  have hd : 0≤(highD k:ℝ) := by
    have hh (j : Fin 3) : 0≤highD j := by fin_cases j <;> decide
    exact_mod_cast hh k
  have hstep : nodeFraction (endIndex i true)=nodeFraction (endIndex i false)+1/100 := by
    simp [nodeFraction,endIndex];ring
  have edge (a : Fin 6) : edgeShift a (diagnostic S)≤edgeLimit a := by
    let A := y-(lowA k:ℝ)/10^8+edgeShift a (diagnostic S)-edgeLimit a
    let b := x-y+D-(lowB k:ℝ)/10^8
    let d := D-(highD k:ℝ)/10^8
    have H (t : ℝ) : A+b*t-d*t^2=pairValue S V t-lowerQuadratic k t+edgeShift a (diagnostic S)-edgeLimit a := by
      rw [shape];dsimp [A,b,d,lowerQuadratic];ring
    have endp (right : Bool) : let j:=endIndex i right
        A+b*nodeFraction j-d*(nodeFraction j)^2+19/40000≤0 := by
      dsimp only
      rw [H]
      have hh := node_bound hs hv same i right a
      change _≤lowerQuadratic k (nodeFraction (endIndex i right))+edgeLimit a at hh
      linarith only [hh]
    have hcur : d≤19 := by dsimp [d];linarith only [hd,hD]
    have hh := quadratic_between hcur hstep hi (endp false) (endp true)
    rw [H] at hh
    linarith only [hh,hL]
  have h0 := edge 0
  have h1 := edge 1
  have h2 := edge 2
  have h3 := edge 3
  have h4 := edge 4
  have h5 := edge 5
  norm_num [edgeShift,edgeLimit,boxCoord,coarseEdge,perturbSign,nodePerturb,den] at h0 h1 h2 h3 h4 h5
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

end
end ConfidenceBalls.Contact.Peak.Upper
