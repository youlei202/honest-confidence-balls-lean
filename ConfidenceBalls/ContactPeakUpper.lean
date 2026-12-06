module

public import ConfidenceBalls.ContactPeakGrid
public import ConfidenceBalls.ContactPeakUpperData
public import ConfidenceBalls.ContactPeakUpperMath
public import Mathlib.Analysis.Complex.Exponential

/-! Interpretation of the 400 integer certificates as real positive-definite
dual certificates for the continuous mixed problem. -/

@[expose] public section

noncomputable section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set
open scoped Matrix

def Six.mat (m : Six) : M3 := sym3 m.a m.b m.c m.d m.e m.f

theorem Six.det_mat (m : Six) : m.mat.det = (m.det : ℝ) := by
  simp [Six.mat,sym3,Matrix.det_fin_three,Six.det]
  ring

theorem Six.mat_scale (m : Six) (s : ℤ) : (m.scale s).mat = (s:ℝ) • m.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Six.scale,Six.mat,sym3]

theorem Six.mat_sub (m n : Six) : (m.sub n).mat = m.mat - n.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Six.sub,Six.mat,sym3]

theorem Six.pd (m : Six) (hp : PositiveMinors m) : m.mat.PosDef := by
  apply pdThree
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · change (0:ℝ) < m.a
    exact_mod_cast hp.1
  · change (0:ℝ) < (m.a:ℝ)*m.d-(m.b:ℝ)^2
    exact_mod_cast hp.2.1
  · rw [m.det_mat]
    exact_mod_cast hp.2.2

def P (f : Bool) : M3 := ((cleanDen f : ℝ)⁻¹) • (cleanCode f).mat
def U (i : ℕ) (r : Row) (f : Bool) (numerator : Option ℤ := none) : M3 := ((dualDen r f : ℝ)⁻¹) • (dualNumerator i r f numerator).mat
def Q (i : ℕ) (r : Row) (f : Bool) (numerator : Option ℤ := none) : M3 := G⁻¹-(2:ℝ) • U i r f numerator
def lam (r : Row) (f : Bool) : ℝ := multiplier r f / (den:ℝ)
def eps (r : Row) (f : Bool) : ℝ := shift r f / (den:ℝ)
def cap (i : ℕ) (r : Row) (f : Bool) (numerator : Option ℤ := none) : ℝ :=
  lam r f*(1-log (G.det*(Q i r f numerator).det)/2)+15*eps r f

private theorem gCodeMat : gCode.mat = (191:ℝ) • G⁻¹ := by
  rw [precision_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [gCode,Six.mat,sym3,precision]

private theorem denPos {i : ℕ} {r : Row} {f : Bool} {numerator : Option ℤ} (hr : FaceValid i r f numerator) : 0 < (dualDen r f : ℝ) := by
  have hp := hr.1
  exact_mod_cast (show 0 < dualDen r f by unfold dualDen den; positivity)

private theorem q_eq {i : ℕ} {r : Row} {f : Bool} {numerator : Option ℤ} (hr : FaceValid i r f numerator) :
    Q i r f numerator = (191*(dualDen r f : ℝ))⁻¹ • (momentSlack i r f numerator).mat := by
  rw [momentSlack,Six.mat_sub,Six.mat_scale,Six.mat_scale,gCodeMat]
  ext a b
  simp [Q,U,Matrix.smul_apply,smul_eq_mul]
  field_simp [(denPos hr).ne']
  ring

private theorem p_eq {i : ℕ} {r : Row} {f : Bool} {numerator : Option ℤ} (hr : FaceValid i r f numerator) :
    P f-U i r f numerator = ((cleanDen f : ℝ)*(dualDen r f : ℝ))⁻¹ • (cleanSlack i r f numerator).mat := by
  have hc : (0:ℝ)<cleanDen f := by cases f <;> norm_num [cleanDen]
  rw [cleanSlack,Six.mat_sub,Six.mat_scale,Six.mat_scale]
  ext a b
  simp [P,U,Matrix.smul_apply,smul_eq_mul]
  field_simp [(denPos hr).ne',hc.ne']

theorem feasibleMatrices {i : ℕ} {r : Row} {f : Bool} {numerator : Option ℤ} (hr : FaceValid i r f numerator) :
    (P f - U i r f numerator).PosDef ∧ (Q i r f numerator).PosDef := by
  have hd := denPos hr
  have hc : (0:ℝ)<cleanDen f := by cases f <;> norm_num [cleanDen]
  rw [p_eq hr,q_eq hr]
  exact ⟨(Six.pd _ hr.2.2.2.1).smul (by positivity), (Six.pd _ hr.2.2.2.2.1).smul (by positivity)⟩

private theorem scaledExpSeries (D y : ℤ) (hD : 0 < D) (n : ℕ) :
    (expNumerator D y n : ℝ) / ((n.factorial:ℝ)*(D:ℝ)^n) =
      ∑ j ∈ Finset.range (n+1), ((y:ℝ)/(D:ℝ))^j/(j.factorial:ℝ) := by
  have hd : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  induction n with
  | zero => simp [expNumerator]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih,expNumerator,Nat.factorial_succ]
    push_cast
    rw [pow_succ (D:ℝ),div_pow]
    have hf : (n.factorial:ℝ) ≠ 0 := by positivity
    field_simp [hd,hf]
    ring

private theorem detRatio {i : ℕ} {r : Row} {f : Bool} {numerator : Option ℤ} (hr : FaceValid i r f numerator) :
    G.det*(Q i r f numerator).det = ((momentSlack i r f numerator).det:ℝ)/(ratioDen r f:ℝ) := by
  rw [q_eq hr,Matrix.det_smul,Six.det_mat]
  have hg : G.det = 191/8000 := by norm_num [G,sym3,Matrix.det_fin_three]
  rw [hg]
  simp [ratioDen]
  field_simp [(denPos hr).ne']
  ring

/-- Each rounded negative-log witness is validated by an exact exponential series. -/
theorem negLog_le {i : ℕ} {r : Row} {f : Bool} {numerator : Option ℤ} (hr : FaceValid i r f numerator) :
    -log (G.det*(Q i r f numerator).det) ≤ (logCode r f:ℝ)/(logDen:ℝ) := by
  have hd := denPos hr
  have hrd : (0:ℝ)<ratioDen r f := by simp [ratioDen]; positivity
  have hpd : (0:ℝ)<(momentSlack i r f numerator).det := by exact_mod_cast hr.2.2.2.2.1.2.2
  have he : (0:ℝ)<expDen := by norm_num [expDen,logDen,Nat.factorial_succ]
  have hf : (ratioDen r f:ℝ)*(expDen:ℝ) ≤
      ((momentSlack i r f numerator).det:ℝ)*(expNumerator logDen (logCode r f) 20:ℝ) := by exact_mod_cast hr.2.2.2.2.2
  have hx : (0:ℝ) ≤ (logCode r f:ℝ)/(logDen:ℝ) :=
    div_nonneg (by exact_mod_cast hr.2.2.1) (by norm_num [logDen])
  have hs := Real.sum_le_exp_of_nonneg hx 21
  rw [← scaledExpSeries logDen (logCode r f) (by norm_num [logDen]) 20] at hs
  have hE : (expDen:ℝ) = ((20:ℕ).factorial:ℝ)*(logDen:ℝ)^20 := by simp [expDen]
  rw [← hE] at hs
  have lower : (ratioDen r f:ℝ)/((momentSlack i r f numerator).det:ℝ) ≤ exp ((logCode r f:ℝ)/logDen) :=
    ((div_le_div_iff₀ hpd he).2 (by simpa [mul_comm] using hf)).trans hs
  rw [detRatio hr,← log_inv,inv_div]
  exact (log_le_iff_le_exp (div_pos hrd hpd)).2 lower

theorem capTotalCode {i : ℕ} {r : Row} (hr : RowValid i r) :
    cap i r true + cap i r false ≤ (capCode r:ℝ)/(2*(den:ℝ)*logDen) := by
  have lp : 0 ≤ lam r true := div_nonneg (by exact_mod_cast hr.1.1.le) (by norm_num [den])
  have lq : 0 ≤ lam r false := div_nonneg (by exact_mod_cast hr.2.1.1.le) (by norm_num [den])
  have x := mul_le_mul_of_nonneg_left (negLog_le hr.1) lp
  have y := mul_le_mul_of_nonneg_left (negLog_le hr.2.1) lq
  dsimp only [cap]
  unfold lam eps at *
  norm_num [capCode,multiplier,logCode,shift,logDen,den] at x y ⊢
  nlinarith only [x,y]

/-- Every checked midpoint includes the worst grid interpolation cost. -/
theorem allMidpointDualCaps (i : Fin 400) :
    let r := rows[i.val]!
    cap i r true + cap i r false + 19/640000 ≤ 2153209613/10^9 := by
  have hr := checkedRows i
  have h := capTotalCode hr
  have hc : (capCode rows[i.val]!:ℝ)*640000+19*(den:ℝ)*2*logDen ≤ 2153209613*2*(logDen:ℝ)*640000 := by
    exact_mod_cast hr.2.2
  norm_num [den,logDen] at hc h ⊢
  linarith

private theorem outerDualCaps {i : Fin 400} (hi : i=0 ∨ i=399) :
    cap i rows[i.val]! true + cap i rows[i.val]! false ≤ 1 := by
  apply (capTotalCode (checkedRows i)).trans
  apply (div_le_one (by norm_num [den,logDen])).2
  rcases hi with rfl | rfl
  · exact_mod_cast outerRowCaps.1
  · exact_mod_cast outerRowCaps.2

def label (f : Bool) : Fin 3 := if f then 1 else 2

/-- The closed face slice permits a singular residual and unit cost. -/
def closedFace (f : Bool) (S : M3) : Prop :=
  ∃ T : M3, T.PosDef ∧ (S-T).PosSemidef ∧ faceCost (label f) S T ≤ 1

theorem closedFacePositive {f : Bool} {S : M3} (h : closedFace f S) : S.PosDef := by
  obtain ⟨T,ht,hr,_⟩ := h
  simpa only [add_sub_cancel] using ht.add_posSemidef (show (S-T).PosSemidef from hr)

private theorem penalty_eq (R : M3) (f : Bool) :
    (P f * R).trace = (((clean (label f) G)⁻¹ * clean (label f) R).trace)/2 := by
  cases f
  · rw [show label false = 2 by rfl,clean2_inv,traceTwo]
    norm_num [P,cleanDen,cleanCode,Six.mat,sym3,clean,Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
    ring
  · rw [show label true = 1 by rfl,clean1_inv,traceTwo]
    norm_num [P,cleanDen,cleanCode,Six.mat,sym3,clean,Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
    ring

def fraction (i : ℕ) (f : Bool) (numerator : Option ℤ := none) : ℝ := (fractionCode i f numerator:ℝ)/800
def centerWeight (r : Row) : Fin 2 → ℝ := ![(r.w₁:ℝ)/den,(r.w₂:ℝ)/den]
def extra (r : Row) (H : M2) : ℝ :=
  ((r.k₁:ℝ)*H 0 0+2*r.k₂*H 0 1+r.k₃*H 1 1)/den

theorem scoreIdentity (S : M3) (sym : S.IsSymm) {i : ℕ} {r : Row} {f : Bool} {numerator : Option ℤ}
    (hr : FaceValid i r f numerator) :
    lam r f*(U i r f numerator*S).trace + eps r f*S.trace =
    fraction i f numerator*Fiber.loss (diagnostic S) (anchor S) (centerWeight r) +
    (if f then 1 else -1)*extra r (diagnostic S) := by
  have swap (a b : Fin 3) : S b a = S a b := congrFun (congrFun sym a) b
  have hl : (multiplier r f:ℝ) ≠ 0 := by exact_mod_cast hr.1.ne'
  cases f <;>
    norm_num [lam,eps,U,dualNumerator,dualDen,den,multiplier,shift,extra,fraction,centerWeight,
      Six.mat,sym3,Matrix.trace,Matrix.mul_apply,Gram.loss,Fiber.loss,anchor,diagnostic,
      Matrix.mulVec,Matrix.vecMul,dotProduct,Fin.sum_univ_three,Fin.sum_univ_two,swap 0 1,swap 0 2,swap 1 2] at hl ⊢ <;>
    field_simp <;> ring

theorem fractionSum (i : ℕ) (numerator : Option ℤ := none) : fraction i true numerator+fraction i false numerator=1 := by
  norm_num [fraction,fractionCode]; ring

theorem faceBound {i : ℕ} {r : Row} {numerator : Option ℤ} (f : Bool) (T : M3) (hT : closedFace f T) (tr : T.trace ≤ 15) (val : FaceValid i r f numerator) :
    lam r f * (U i r f numerator*T).trace + eps r f*T.trace ≤ cap i r f numerator := by
  obtain ⟨Z,hz,hd,hc⟩ := hT
  have feas := feasibleMatrices val
  have hl : 0 ≤ lam r f := div_nonneg (by exact_mod_cast val.1.le) (by norm_num [den])
  have he : 0 ≤ eps r f := div_nonneg (by exact_mod_cast val.2.1) (by norm_num [den])
  unfold faceCost at hc
  rw [← penalty_eq] at hc
  simpa [cap,Q,mul_comm (eps r f)] using faceDual hz hd feas.1.posSemidef feas.2 hl he tr hc

/-- Every common closed fiber is bounded at a certified midpoint by evaluating
one center against both true faces. Their two diagnostic terms cancel exactly. -/
theorem midpointUpper {S V : M3} (hs : closedFace true S) (hv : closedFace false V)
    (same : diagnostic S = diagnostic V) (ts : S.trace ≤ 15) (tv : V.trace ≤ 15) (i : Fin 400) :
    let r := rows[i.val]!
    Fiber.value (diagnostic S) (fraction i true • anchor S + fraction i false • anchor V) ≤
      cap i r true + cap i r false := by
  let r := rows[i.val]!
  have hr : RowValid i r := checkedRows i
  have ds := closedFacePositive hs
  have dv := closedFacePositive hv
  have dh : (diagnostic S).PosDef := ds.submatrix (Fin.succ_injective 2)
  have h1 := faceBound true S hs ts hr.1
  have h2 := faceBound false V hv tv hr.2.1
  rw [scoreIdentity S ds.isHermitian.isSymm hr.1] at h1
  rw [scoreIdentity V dv.isHermitian.isSymm hr.2.1, ← same] at h2
  have h := Fiber.lower dh (fraction i true • anchor S + fraction i false • anchor V) (centerWeight r)
  rw [Fiber.loss_affine _ _ _ _ (fractionSum i)] at h
  dsimp only
  apply h.trans
  change _ ≤ cap i r true + cap i r false
  simp at h1 h2
  linarith

private def marginal (f own : Bool) : M3 := if own then
  (if f then sym3 0 0 0 (16/41) 0 0 else sym3 0 0 0 0 0 (1/3))
  else sym3 (2/5) 0 0 0 0 0

private def pad (f : Bool) (a b d : ℝ) : M3 :=
  if f then sym3 a b 0 d 0 0 else sym3 a 0 b 0 0 d

private theorem nonnegativeTwo {a b d : ℝ} (ha : 0 < a) (hd : 0 ≤ a*d-b^2) (x y : ℝ) :
    0 ≤ a*x^2+2*b*x*y+d*y^2 := by
  apply (mul_nonneg_iff_of_pos_left ha).1
  nlinarith only [sq_nonneg (a*x+b*y),mul_nonneg hd (sq_nonneg y)]

private theorem padNonnegative (f : Bool) {a b d : ℝ} (ha : 0 < a) (hd : 0 ≤ a*d-b^2) :
    (pad f a b d).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply isHermitian_iff_isSymm.2
    ext i j
    cases f <;> fin_cases i <;> fin_cases j <;> rfl
  · intro w
    cases f
    · have h := nonnegativeTwo ha hd (w 0) (w 2)
      simp [pad,sym3,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
      nlinarith only [h]
    · have h := nonnegativeTwo ha hd (w 0) (w 1)
      simp [pad,sym3,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
      nlinarith only [h]

private theorem marginalFacts (f own : Bool) :
    (P f - marginal f own).PosSemidef ∧ (G⁻¹-(2:ℝ) • marginal f own).PosDef ∧
    G.det*(G⁻¹-(2:ℝ) • marginal f own).det=1/5 := by
  constructor
  · have eqn : P f - marginal f own =
        pad f ((P f-marginal f own) 0 0) ((P f-marginal f own) 0 (label f))
          ((P f-marginal f own) (label f) (label f)) := by
      ext k l
      cases f <;> cases own <;> fin_cases k <;> fin_cases l <;>
        norm_num [P,marginal,pad,cleanDen,cleanCode,Six.mat,sym3,label]
    rw [eqn]
    apply padNonnegative <;> cases f <;> cases own <;>
      norm_num [P,marginal,cleanDen,cleanCode,Six.mat,sym3,label]
  · rw [precision_eq]
    constructor
    · apply pdThree
      · ext i j
        cases f <;> cases own <;> fin_cases i <;> fin_cases j <;> norm_num [marginal,precision,sym3]
      all_goals cases f <;> cases own <;> norm_num [marginal,precision,sym3,Matrix.det_fin_three]
    · cases f <;> cases own <;> norm_num [marginal,precision,G,sym3,Matrix.det_fin_three]

/-- Every clean coordinate is below 4.6 times its design variance. Here a
fixed rank-one tilt is enough and avoids a numerical chi-square quantile. -/
theorem cleanDiagonal {f : Bool} {S : M3} (hs : closedFace f S) :
    S 0 0 ≤ 23/5 ∧ S (label f) (label f) ≤ (23/5)*G (label f) (label f) := by
  obtain ⟨T,ht,hr,hc⟩ := hs
  unfold faceCost at hc
  rw [← penalty_eq] at hc
  have lg : log 5 < 5/3 := by
    apply (log_lt_iff_lt_exp (by norm_num)).2
    apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤5/3) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
  have h (own : Bool) : (marginal f own*S).trace < 11/6 := by
    obtain ⟨hP,hU,det⟩ := marginalFacts f own
    have d := faceDual (lam:=1) (e:=0) ht hr hP hU (by norm_num) (by norm_num)
      (le_rfl : S.trace ≤ S.trace) hc
    rw [det,one_div,log_inv] at d
    linarith
  have anchorTest := h false
  have ownTest := h true
  cases f <;> norm_num [marginal,label,G,sym3,Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,
    Fin.sum_univ_three] at anchorTest ownTest ⊢ <;> constructor <;> linarith

theorem commonTraceBounds {S V : M3} (hs : closedFace true S) (hv : closedFace false V)
    (same : diagnostic S = diagnostic V) : S.trace ≤ 15 ∧ V.trace ≤ 15 := by
  have h1 := cleanDiagonal hs
  have h2 := cleanDiagonal hv
  have eq1 : S 1 1 = V 1 1 := congrFun (congrFun same 0) 0
  have eq2 : S 2 2 = V 2 2 := congrFun (congrFun same 1) 1
  norm_num [label,G,sym3,Matrix.trace,Fin.sum_univ_three] at h1 h2 ⊢
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

private theorem liftedLoss (S : M3) (sym : S.IsSymm) (w : Fin 2 → ℝ) :
    Gram.loss S ![1,w 0,w 1] = Fiber.loss (diagnostic S) (anchor S) w := by
  have swap (a b : Fin 3) : S b a = S a b := congrFun (congrFun sym a) b
  simp [Gram.loss,Fiber.loss,anchor,diagnostic,Matrix.mulVec,dotProduct,
    Fin.sum_univ_two,Fin.sum_univ_three,swap 0 1,swap 0 2]
  ring

private theorem schurNonnegative {S : M3} (hs : S.PosDef) :
    0 ≤ Fiber.value (diagnostic S) (anchor S) := by
  let w := Fiber.center (diagnostic S) (anchor S)
  have hw := Gram.loss_nonneg hs.posSemidef ![1,w 0,w 1]
  rw [liftedLoss _ hs.isHermitian.isSymm] at hw
  exact (Fiber.attains (hs.submatrix (Fin.succ_injective 2)) (anchor S)) ▸ hw

private theorem parallelogram (H : M2) (u v : Fin 2 → ℝ) :
    Gram.loss H (u-v) + Gram.loss H (u+v) = 2*(Gram.loss H u+Gram.loss H v) := by
  simp [Gram.loss,mulVec_add,mulVec_sub,dotProduct_add,dotProduct_sub,add_dotProduct,sub_dotProduct]
  ring

def pairValue (S V : M3) (q : ℝ) :=
  Fiber.value (diagnostic S) (q • anchor S+(1-q) • anchor V)

theorem pair_quadratic {S V : M3} (hs : closedFace true S) (hv : closedFace false V)
    (same : diagnostic S=diagnostic V) :
    ∃ x y D : ℝ, 0≤x ∧ 0≤y ∧ 0≤D ∧ D≤19 ∧
      ∀t,pairValue S V t=y+(x-y+D)*t-D*t^2 := by
  let H := diagnostic S
  let X := anchor S
  let Y := anchor V
  let x := Fiber.value H X
  let y := Fiber.value H Y
  let D := Gram.loss H⁻¹ (X.2-Y.2)
  have sh := closedFacePositive hs
  have vh := closedFacePositive hv
  have hh : H.PosDef := sh.submatrix (Fin.succ_injective 2)
  have hX : 0 ≤ x := schurNonnegative sh
  have hY : 0 ≤ y := by simpa [y,H,Y,same] using schurNonnegative vh
  have hD : 0 ≤ D := Gram.loss_nonneg hh.inv.posSemidef _
  have Dc : D ≤ 19 := by
    have h1 : 0 ≤ X.1-Gram.loss H⁻¹ X.2 := hX
    have h2 : 0 ≤ Y.1-Gram.loss H⁻¹ Y.2 := hY
    have s0 : X.1 ≤ 23/5 := (cleanDiagonal hs).1
    have v0 : Y.1 ≤ 23/5 := (cleanDiagonal hv).1
    exact show Gram.loss H⁻¹ (X.2-Y.2) ≤ 19 by
      linarith [parallelogram H⁻¹ X.2 Y.2,Gram.loss_nonneg hh.inv.posSemidef (X.2+Y.2)]
  have shape (t : ℝ) : Fiber.value H (t • X + (1-t) • Y) = y+(x-y+D)*t-D*t^2 := by
    rw [show t • X + (1-t) • Y = Y+t • (X-Y) by module, Fiber.mixture]
    change (1-t)*y+t*x+t*(1-t)*D = _
    ring
  exact ⟨x,y,D,hX,hY,hD,Dc,shape⟩

/-- A common feasible pair with value above a proposed cap must have a
midpoint within the quadratic rounding error of that cap. -/
theorem continuousGrid {S V : M3} (hs : closedFace true S) (hv : closedFace false V)
    (same : diagnostic S = diagnostic V) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) {M : ℝ} (hM : 2≤M)
    (mid : ∀ i : Fin 400,Fiber.value (diagnostic S) (fraction i true • anchor S+fraction i false • anchor V)+19/640000≤M) :
    Fiber.value (diagnostic S) (p • anchor S+(1-p) • anchor V)≤M := by
  let H := diagnostic S
  let X := anchor S
  let Y := anchor V
  obtain ⟨x,y,D,hX,hY,hD,Dc,shape⟩ := pair_quadratic hs hv same
  change ∀ t : ℝ,Fiber.value H (t • X+(1-t) • Y)=y+(x-y+D)*t-D*t^2 at shape
  obtain ⟨ts,tv⟩ := commonTraceBounds hs hv same
  have hm (i : Fin 400) : let t := (2*(i:ℝ)+1)/800
      y+(x-y+D)*t-D*t^2 ≤ cap i rows[i.val]! true + cap i rows[i.val]! false := by
    have cert := midpointUpper hs hv same ts tv i
    have fc : fraction i false = 1-fraction i true := by linarith [fractionSum i]
    change Fiber.value H (fraction i true • X + fraction i false • Y) ≤ _ at cert
    rw [fc,shape] at cert
    simpa [fraction,fractionCode] using cert
  have e0 := (hm 0).trans (outerDualCaps (i:=0) (Or.inl rfl))
  have e1 := (hm 399).trans (outerDualCaps (i:=399) (Or.inr rfl))
  norm_num at e0 e1
  change Fiber.value H (p • X+(1-p) • Y) ≤ _
  rw [shape]
  apply quadraticGrid hD Dc (by linarith) (by linarith) _ hp
  intro i
  have cert := mid i
  have fc : fraction i false = 1-fraction i true := by linarith [fractionSum i]
  change Fiber.value H (fraction i true • X+fraction i false • Y)+19/640000≤M at cert
  rw [fc,shape] at cert
  simpa [fraction,fractionCode] using cert

/-- All feasible pairs and all continuous mixing weights, including endpoints.
This closes the upper certificate for the unrestricted mixed peak. -/
theorem continuousPeakUpper {S V : M3} (hs : closedFace true S) (hv : closedFace false V)
    (same : diagnostic S = diagnostic V) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    Fiber.value (diagnostic S) (p • anchor S + (1-p) • anchor V) ≤ 2153209613/10^9 := by
  apply continuousGrid hs hv same hp (by norm_num)
  intro i
  have tr := commonTraceBounds hs hv same
  exact (add_le_add (midpointUpper hs hv same tr.1 tr.2 i) (le_rfl : 19/640000≤(19/640000:ℝ))).trans (allMidpointDualCaps i)

/-- Values of the two-face mixed optimization at dimension ratio one.
An optional diagnostic constraint includes the unrestricted peak and a shell
on either label in the same definition. -/
def mixedValues (accept : M2 → Prop) : Set ℝ :=
  {v | ∃ (S V : M3) (t : ℝ), closedFace true S ∧ closedFace false V ∧
    diagnostic S = diagnostic V ∧ accept (diagnostic S) ∧ t ∈ Icc (0:ℝ) 1 ∧
    v = Fiber.value (diagnostic S) (t • anchor S+(1-t) • anchor V)}

private theorem fromStrict {f : Bool} {S : M3} (h : strictlyFaceFeasible (label f) S) :
    closedFace f S := by
  obtain ⟨T,ht,hr,hc⟩ := h
  exact ⟨T,ht,hr.posSemidef,hc.le⟩

/-- A two-sided kernel-checked bound on the actual variational supremum whenever
the diagnostic filter contains the primal witness. -/
theorem mixedPeakBracket (accept : M2 → Prop) (haccept : accept (diagnostic S₁)) :
    2153172433/10^9 < sSup (mixedValues accept) ∧ sSup (mixedValues accept) ≤ 2153209613/10^9 := by
  let v := Fiber.value (diagnostic S₁) (p • anchor S₁+(1-p) • anchor S₂)
  have lower : v ∈ mixedValues accept :=
    ⟨S₁,S₂,p,fromStrict (f:=true) faceOneFeasible,fromStrict (f:=false) faceTwoFeasible,
      sameDiagnostic,haccept,by constructor <;> norm_num [p],rfl⟩
  have allLe : ∀ v ∈ mixedValues accept, v ≤ 2153209613/10^9 := by
    rintro _ ⟨S,V,t,hs,hv,same,_,hp,rfl⟩
    exact continuousPeakUpper hs hv same hp
  exact ⟨mixtureSchur.trans_le (le_csSup ⟨_,allLe⟩ lower), csSup_le ⟨_,lower⟩ allLe⟩

/-- The unrestricted peak and the two genuine prescribed shells use the same
400-cell upper certificate. -/
theorem unrestrictedAndShellPeaks :
    let bracket := fun a : M2 → Prop ↦ 2153172433/10^9 < sSup (mixedValues a) ∧
      sSup (mixedValues a) ≤ 2153209613/10^9
    bracket (fun _ ↦ True) ∧ bracket (fun h ↦ nominalCost h 1 ((273/100)^2) ≤ 1) ∧
      bracket (fun h ↦ nominalCost h 0 ((253/100)^2) ≤ 1) :=
  ⟨mixedPeakBracket _ trivial, mixedPeakBracket _ nominalShells.1.le, mixedPeakBracket _ nominalShells.2.le⟩

end ConfidenceBalls.Contact.Peak.Upper
