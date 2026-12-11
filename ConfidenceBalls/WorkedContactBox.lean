module

public import ConfidenceBalls.ContactThresholds
public import ConfidenceBalls.ContactJumpBox

/-!
# Tightened contact lower bounds and micro-box localization for the worked design

Using rational diagnostic witnesses just below the true contact squared lengths
`B*` and six perturbed Chernoff supporting planes around the contact normals,
every feasible diagnostic matrix `H` at either contact is localized to a
coordinate box of radius `(7 × 10⁻⁷, 3 × 10⁻⁷, 9 × 10⁻⁷)`. Only the inequality
`tightB f ≤ B*` is proved; numerically the gap is about `2 × 10⁻¹⁴`.
-/

@[expose] public section

namespace ConfidenceBalls.Worked.LeftCert

open Set Real Matrix Contact Contact.Diagnostic

noncomputable section

/-- `n`-term odd-power Mercator series lower bound for `log r` (`r ≥ 1`). -/
def lowerLogN (n : ℕ) (r : ℝ) : ℝ :=
  let t := (r - 1) / (r + 1)
  2 * ∑ k ∈ Finset.range n, t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)

theorem lowerLogN_le {r : ℝ} (hr : 1 ≤ r) (n : ℕ) : lowerLogN n r ≤ log r := by
  let t := (r - 1) / (r + 1)
  have hd : 0 < r + 1 := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have hs : t < 1 := (div_lt_one hd).2 (by linarith)
  have eqn : (1 + t) / (1 - t) = r := by
    apply (div_eq_iff (by linarith : 1 - t ≠ 0)).2
    dsimp [t]; field_simp; ring
  have h := sum_range_le_log_div ht hs n
  rw [eqn] at h
  unfold lowerLogN
  dsimp only [t] at h ⊢
  linarith

theorem log_neg_of_exp_series {r y : ℝ} (hr : 0 < r) (hy : 0 ≤ y) (n : ℕ)
    (hc : r⁻¹ ≤ ∑ j ∈ Finset.range n, y ^ j / (j.factorial : ℝ)) :
    -y ≤ log r := by
  have h := (log_le_iff_le_exp (inv_pos.2 hr)).2 (hc.trans (sum_le_exp_of_nonneg hy n))
  rw [log_inv] at h
  linarith

def tightH (f : Bool) : Sym := if f then
  ⟨1692327135899991 / 625000000000000, -601206213000297 / 625000000000000,
    37593644661260463 / 10000000000000000⟩
  else
  ⟨1284449525926399 / 400000000000000, -601206213000297 / 625000000000000,
    15850088297209671 / 5000000000000000⟩

def tightB (f : Bool) : ℝ := if f then
  2479606654582731 / 250000000000000
  else
  8471989403157661 / 1000000000000000

def tightAngle : ℝ := 2462137037591363 / 2500000000000000

def tightRoot (f : Bool) : ℝ := if f then
  32761885318620523 / 1000000000000000
  else
  8190471329655129 / 250000000000000

def tightYN (f : Bool) : ℝ := if f then
  42695678314737 / 10000000000000000
  else
  21347839157369 / 5000000000000000

def tightYJ (f : Bool) : ℝ := if f then
  166004652214633 / 1250000000000000
  else
  664018608858531 / 5000000000000000

private def tightRatioN (f : Bool) : ℝ :=
  (tightH f).det / covariance.det * (1 - tightAngle ^ 2)

private def tightVarRatio (f : Bool) : ℝ :=
  z (tightH f) (!f) / colDiag (!f)

private def tightRatioJ (f : Bool) : ℝ :=
  (tightH f).det / covariance.det / tightVarRatio f

def tightDualRatio : ℝ := 9978987665235819 / 10000000000000000

def tightNormal (f : Bool) : Sym := if f then
  ⟨1288043656872177 / 10000000000000000, 279749563787539 / 2500000000000000,
    -3185772820276427 / 10000000000000000⟩
  else
  ⟨-74593705060131 / 200000000000000, 279749563787539 / 2500000000000000,
    275050989227913 / 2500000000000000⟩

def tightShifted (f : Bool) (k : ℝ) : Sym :=
  ⟨precision.a + k * (tightNormal f).a, precision.b + k * (tightNormal f).b,
    precision.d + k * (tightNormal f).d⟩

def tightW0 (f : Bool) : Sym := tightShifted f (-2)
def tightZ0 (f : Bool) : Sym := tightShifted f (2 / tightDualRatio)

def tightYZ0 (f : Bool) : ℝ := if f then
  1328037217717017 / 10000000000000000
  else
  1328037217717019 / 10000000000000000

def h0 (f : Bool) : Sym := if f then
  ⟨13538617087 / 5000000000, -601206213 / 625000000, 37593644661 / 10000000000⟩
  else
  ⟨8027809537 / 2500000000, -601206213 / 625000000, 15850088297 / 5000000000⟩

def ea : ℝ := 7 / 10 ^ 7
def eb : ℝ := 3 / 10 ^ 7
def ed : ℝ := 9 / 10 ^ 7

/-- Coordinate micro-box centered at the rational approximation `h0 f` to the
contact diagnostic `H*`. -/
def MicroBox (f : Bool) (H : Sym) : Prop :=
  |H.a - (h0 f).a| ≤ ea ∧ |H.b - (h0 f).b| ≤ eb ∧ |H.d - (h0 f).d| ≤ ed

private def boxStep : ℝ := 1 / 10 ^ 7

private def microPrec (f : Bool) (k : Fin 6) : Sym :=
  let W := tightW0 f
  match k.val with
  | 0 => ⟨W.a - 2 * boxStep, W.b, W.d⟩
  | 1 => ⟨W.a + 2 * boxStep, W.b, W.d⟩
  | 2 => ⟨W.a, W.b - boxStep, W.d⟩
  | 3 => ⟨W.a, W.b + boxStep, W.d⟩
  | 4 => ⟨W.a, W.b, W.d - 2 * boxStep⟩
  | _ => ⟨W.a, W.b, W.d + 2 * boxStep⟩

private def microCoord (H : Sym) (k : Fin 6) : ℝ :=
  match k.val with
  | 0 => H.a
  | 1 => -H.a
  | 2 => H.b
  | 3 => -H.b
  | 4 => H.d
  | _ => -H.d

private def microLimit (f : Bool) (k : Fin 6) : ℝ :=
  match k.val with
  | 0 => (h0 f).a + ea
  | 1 => -(h0 f).a + ea
  | 2 => (h0 f).b + eb
  | 3 => -(h0 f).b + eb
  | 4 => (h0 f).d + ed
  | _ => -(h0 f).d + ed

local macro "box_norm" : tactic => `(tactic|
  norm_num [lowerLogN, tightH, tightB, tightAngle, tightRoot, tightYN, tightYJ,
    tightRatioN, tightVarRatio, tightRatioJ, tightDualRatio, tightNormal, tightShifted,
    tightW0, tightZ0, tightYZ0, h0, ea, eb, ed, boxStep, microPrec, microCoord, microLimit,
    Diagnostic.slope, invForm, form, Sym.adj, Sym.det, Sym.Pos, covariance, precision, pairing,
    colX, colY, colDiag, z, Finset.sum_range_succ, Nat.factorial_succ])

private theorem tight_primal_logs (f : Bool) :
    -tightYN f ≤ log (tightRatioN f) ∧ tightYJ f ≤ log (tightRatioJ f) := by
  constructor
  · apply log_neg_of_exp_series (by cases f <;> box_norm) (by cases f <;> box_norm) 12
    cases f <;> box_norm
  · apply le_trans _ (lowerLogN_le (by cases f <;> box_norm) 8)
    cases f <;> box_norm

theorem tight_contact_feasible (f : Bool) :
    (tightH f).Pos ∧ 0 < tightB f ∧
      nominal (tightH f) f (tightB f) < 1 ∧ competing (tightH f) (!f) < 1 := by
  have hH : (tightH f).Pos := by cases f <;> constructor <;> box_norm
  have hB : 0 < tightB f := by cases f <;> box_norm
  have hdet : 0 < (tightH f).det / covariance.det := div_pos hH.2 (by box_norm)
  have hl := tight_primal_logs f
  refine ⟨hH, hB, ?_, ?_⟩
  · have ht : tightAngle ∈ Ioo (-1 : ℝ) 1 := by constructor <;> box_norm
    have ha : 0 ≤ tightAngle := by box_norm
    have ht' : 0 < 1 - tightAngle ^ 2 := by box_norm
    have reward := Peak.angle_le (sqrt_nonneg (tightB f * z (tightH f) f)) ht
    have hlog := hl.1
    unfold tightRatioN at hlog
    rw [log_mul hdet.ne' ht'.ne'] at hlog
    have hroot : tightRoot f ≤ √(tightB f * z (tightH f) f) := by
      apply le_sqrt_of_sq_le
      cases f <;> box_norm
    have har : (pairing precision (tightH f) - 2 + tightB f * colDiag f) / 2 +
        tightYN f / 2 - tightRoot f * tightAngle < 1 := by
      cases f <;> box_norm
    unfold nominal Angular.nominal central
    rw [envelopeAgrees]
    linarith only [reward, hlog, har, mul_le_mul_of_nonneg_right hroot ha]
  · have hv : 1 < tightVarRatio f := by cases f <;> box_norm
    have hlog := hl.2
    unfold tightRatioJ at hlog
    rw [log_div hdet.ne' (by linarith : tightVarRatio f ≠ 0)] at hlog
    have har : (pairing precision (tightH f) - 1 - tightVarRatio f - tightYJ f) / 2 < 1 := by
      cases f <;> box_norm
    change central (tightH f) - Angular.positiveCost 1 (tightVarRatio f) < 1
    rw [Angular.positiveCost, ite_eq_left hv, div_one, one_mul]
    unfold central
    linarith

/-- Certified tightened lower bound `tightB f ≤ (Diagnostic.contact f)^2`. -/
theorem tight_contact_lower (f : Bool) : tightB f ≤ (Diagnostic.contact f) ^ 2 := by
  obtain ⟨hh, hp, hn, hj⟩ := tight_contact_feasible f
  have hmem : tightB f ∈ feasible f := ⟨hp.le, tightH f, hh, hn.le, hj.le⟩
  have hbdd : BddAbove (feasible f) :=
    ⟨(excludedFrom f) ^ 2, fun b hb => le_of_lt (lt_of_not_ge fun hge => exclusion f hge hb)⟩
  have hle : tightB f ≤ sSup (feasible f) := le_csSup hbdd hmem
  have hnn : 0 ≤ sSup (feasible f) := hp.le.trans hle
  unfold Diagnostic.contact
  rwa [Real.sq_sqrt hnn]

theorem tight_W0_data (f : Bool) :
    (tightW0 f).Pos ∧ 0 ≤ Diagnostic.slope (tightW0 f) f ∧
      lowerLogN 8 (covariance.det * (tightW0 f).det) ≤ log (covariance.det * (tightW0 f).det) := by
  refine ⟨by cases f <;> box_norm, by cases f <;> box_norm, ?_⟩
  exact lowerLogN_le (by cases f <;> box_norm) 8

private theorem tight_Z0_data (f : Bool) :
    (tightZ0 f).Pos ∧ 0 ≤ Diagnostic.slope (tightZ0 f) (!f) ∧
      -tightYZ0 f ≤ log (covariance.det * (tightZ0 f).det) := by
  refine ⟨by cases f <;> box_norm, by cases f <;> box_norm, ?_⟩
  apply log_neg_of_exp_series (by cases f <;> box_norm) (by cases f <;> box_norm) 12
  cases f <;> box_norm

private theorem micro_balance (f : Bool) (k : Fin 6) (H : Sym) :
    (pairing precision H - pairing (microPrec f k) H) / 2 +
      tightDualRatio * (pairing precision H - pairing (tightZ0 f) H) / 2 =
    boxStep * microCoord H k := by
  cases f <;> fin_cases k <;>
    norm_num [microPrec, microCoord, tightW0, tightZ0, tightShifted, tightNormal, tightDualRatio,
      boxStep, precision, pairing] <;> ring

private theorem micro_data (f : Bool) (k : Fin 6) :
    let U := microPrec f k
    let d := covariance.det * U.det
    U.Pos ∧ 0 ≤ Diagnostic.slope U f ∧ 1 ≤ d ∧
      1 + tightDualRatio - (lowerLogN 5 d - tightDualRatio * tightYZ0 f) / 2 -
        tightB f * Diagnostic.slope U f ≤ boxStep * microLimit f k := by
  cases f <;> fin_cases k <;> box_norm

/-- Every diagnostic matrix `H` simultaneously feasible on the nominal shell at
`B ≥ tightB f` (in particular at `B = (contact f)^2`) and on the competing face
lies inside `MicroBox f`. -/
theorem micro_box (f : Bool) {H : Sym} (hp : H.Pos) {B : ℝ} (hb : tightB f ≤ B)
    (hn : nominal H f B ≤ 1) (hj : competing H (!f) ≤ 1) : MicroBox f H := by
  have hw : 0 ≤ tightDualRatio := by box_norm
  have hB0 : 0 ≤ B := (tight_contact_feasible f).2.1.le.trans hb
  obtain ⟨hv, hsv, hlogZ⟩ := tight_Z0_data f
  have allK (k : Fin 6) : microCoord H k ≤ microLimit f k := by
    obtain ⟨hu, hsu, hd, hwit⟩ := micro_data f k
    have H₁ := (directionalSupport hp hu f hB0).trans hn
    have H₂ := mul_le_mul_of_nonneg_left ((competingSupport hp hv (!f) hsv).trans hj) hw
    have hl := lowerLogN_le hd 5
    have hstep_pos : 0 < boxStep := by box_norm
    have hmul : boxStep * microCoord H k ≤ boxStep * microLimit f k := by
      linarith only [H₁, H₂, hl, mul_le_mul_of_nonneg_left hlogZ hw, hwit,
        micro_balance f k H, mul_le_mul_of_nonneg_right hb hsu]
    exact le_of_mul_le_mul_left hmul hstep_pos
  have h0' : H.a ≤ (h0 f).a + ea := allK 0
  have h1' : -H.a ≤ -(h0 f).a + ea := allK 1
  have h2' : H.b ≤ (h0 f).b + eb := allK 2
  have h3' : -H.b ≤ -(h0 f).b + eb := allK 3
  have h4' : H.d ≤ (h0 f).d + ed := allK 4
  have h5' : -H.d ≤ -(h0 f).d + ed := allK 5
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

end
end ConfidenceBalls.Worked.LeftCert
