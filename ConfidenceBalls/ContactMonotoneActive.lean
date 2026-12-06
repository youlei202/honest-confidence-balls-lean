module

public import ConfidenceBalls.ContactMonotoneCenter
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The two trusted-pair variances bound every pure value, and an
interior optimum above 0.98 must use a mixing weight in the tested interval. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set Filter
open scoped Matrix Topology

noncomputable section

def pairVar (first : Bool) : ℝ := if first then 49/410 else 1/6
def pairWeight (first : Bool) : Fin 2→ℝ := if first then ![38/41,0] else ![0,5/6]
def pairLift (f : Bool) := (![1,pairWeight f 0,pairWeight f 1] : Fin 3→ℝ)
def pureTilt (f : Bool) := (7/(18*pairVar f)) • vecMulVec (pairLift f) (pairLift f)

private def shiftedPure (f : Bool) : M3 := if f then
  sym3 (62495/12033) (10580/12033) (790/191) (1374760/493353) (-200/191) (980/191) else
  sym3 (4031/573) (1320/191) (425/1719) (1600/191) (-200/191) (19495/10314)

private theorem pure_matrices (f : Bool) :
    (P f-pureTilt f).PosSemidef ∧ (G⁻¹-(2:ℝ) • pureTilt f).PosDef ∧
      G.det*(G⁻¹-(2:ℝ) • pureTilt f).det=2/9 := by
  constructor
  · have h : P f-pureTilt f=pad f ((P f-pureTilt f) 0 0) ((P f-pureTilt f) 0 (label f)) ((P f-pureTilt f) (label f) (label f)) := by
      ext i j;cases f <;> fin_cases i <;> fin_cases j <;> norm_num [P,pureTilt,pairVar,pairLift,pairWeight,pad,Six.mat,sym3,cleanDen,cleanCode,label,Matrix.vecMulVec]
    rw [h]
    apply padNonnegative <;> cases f <;> norm_num [P,pureTilt,pairVar,pairLift,pairWeight,pad,Six.mat,sym3,cleanDen,cleanCode,label,Matrix.vecMulVec]
  · have heq : G⁻¹-(2:ℝ) • pureTilt f=shiftedPure f := by
      rw [precision_eq]
      ext i j;cases f <;> fin_cases i <;> fin_cases j <;> norm_num [pureTilt,pairLift,pairVar,pairWeight,precision,shiftedPure,sym3,Matrix.smul_apply,Matrix.vecMulVec]
    rw [heq]
    constructor
    · apply pdThree
      · ext i j;cases f <;> fin_cases i <;> fin_cases j <;> rfl
      all_goals cases f <;> norm_num [shiftedPure,sym3,Matrix.det_fin_three]
    · cases f <;> norm_num [shiftedPure,sym3,G,Matrix.det_fin_three]

theorem pure_cap {S : M3} {f : Bool} (hs : closedFace f S) :
    Fiber.value (diagnostic S) (anchor S)<(if f then 0.539 else 0.751) := by
  obtain ⟨hP,hU,hdet⟩ := pure_matrices f
  have hh := closedFacePositive hs
  obtain ⟨T,ht,hr,hc⟩ := hs
  unfold faceCost at hc
  rw [←penalty_eq] at hc
  have h := faceDual (lam := 1) (e := 0) ht hr hP hU (by norm_num) (by norm_num) (le_rfl : S.trace≤S.trace) hc
  rw [hdet] at h
  have hv : (pureTilt f*S).trace=(7/(18*pairVar f))*Fiber.loss (diagnostic S) (anchor S) (pairWeight f) := by
    rw [pureTilt,Matrix.smul_mul,trace_smul,Matrix.trace_mul_comm,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    exact congrArg (fun z : ℝ=>7/(18*pairVar f)*z) (liftedLoss _ hh.isHermitian.isSymm _)
  have he : (9/2:ℝ)<exp 1.5042 := by
    apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1.5042) 12)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
  have hl := (log_lt_iff_lt_exp (by norm_num : (0:ℝ)<9/2)).mpr he
  have hn : log (2/9)= -log (9/2) := by rw [←log_inv];norm_num
  have hloss := Fiber.lower (hh.submatrix (Fin.succ_injective 2)) (anchor S) (pairWeight f)
  change Fiber.value (diagnostic S) (anchor S)≤Fiber.loss (diagnostic S) (anchor S) (pairWeight f) at hloss
  rw [hv,hn] at h
  cases f <;> norm_num [pairVar] at h ⊢ <;> linarith only [hloss,h,hl]

theorem active_weight {S V : M3} (hs : closedFace true S) (hv : closedFace false V)
    (same : diagnostic S=diagnostic V) {q : ℝ} (hq : q∈Icc (0:ℝ) 1) (large : 0.98≤pairValue S V q)
    (opt : ∀u∈Icc (0:ℝ) 1,pairValue S V u≤pairValue S V q) : q∈Icc (30/100 : ℝ) (62/100) := by
  obtain ⟨x,y,D,hx,hy,hD,_,sh⟩ := pair_quadratic hs hv same
  have e0 := sh 0
  have e1 := sh 1
  simp [pairValue] at e0 e1
  have h₀ : y<0.751 := by rw [←e0,same];exact pure_cap hv
  have h₁' : Fiber.value (diagnostic S) (anchor S)<0.539 := pure_cap hs
  have h₁ : x<0.539 := by linarith only [e1,h₁']
  let F (u : ℝ) := y+(x-y+D)*u-D*u^2
  have hm : 0.98≤F q := by rw [sh q] at large;exact large
  have hq' : q∈Ioo (0:ℝ) 1 := by
    constructor
    · by_contra! h
      have hh := le_antisymm h hq.1
      rw [hh] at hm
      dsimp [F] at hm;linarith
    · by_contra! h
      have hh := le_antisymm hq.2 h
      rw [hh] at hm
      dsimp [F] at hm;linarith
  have hm' : IsLocalMax F q := by
    apply Filter.Eventually.mono (Ioo_mem_nhds hq'.1 hq'.2)
    intro u hu
    have hh := opt u ⟨hu.1.le,hu.2.le⟩
    rw [sh u,sh q] at hh
    exact hh
  have he : x-y+D-2*D*q=0 := by
    apply hm'.hasDerivAt_eq_zero
    dsimp [F]
    convert (((hasDerivAt_id q).const_mul (x-y+D)).const_add y).sub (((hasDerivAt_id q).pow 2).const_mul D) using 1 <;> (try funext u) <;> simp [Pi.sub_apply]; ring
  have hA : F q=x+D*(1-q)^2 := by dsimp [F];linear_combination (q-1)*he
  have hB : F q=y+D*q^2 := by dsimp [F];linear_combination q*he
  constructor
  · by_contra! h
    have hh : 49*q^2≤9*(1-q)^2 := by nlinarith only [mul_nonneg (by linarith only [h] : 0≤3-10*q) (by linarith only [hq.1] : 0≤3+4*q)]
    linarith only [mul_le_mul_of_nonneg_left hh hD,hA,hB,hm,h₀,hx]
  · by_contra! h
    have hh : 961*(1-q)^2≤361*q^2 := by nlinarith only [mul_nonneg (by linarith only [h] : 0≤50*q-31) (by linarith only [hq.2] : 0≤31-12*q)]
    linarith only [mul_le_mul_of_nonneg_left hh hD,hA,hB,hm,h₁,hy]

end
end ConfidenceBalls.Contact.Peak.Upper
