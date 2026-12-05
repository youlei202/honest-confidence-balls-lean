module

public import ConfidenceBalls.ContactDiagnostic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The two contacts for the worked covariance at dimension ratio one

The lower bounds exhibit rational positive-definite diagnostics at rational
squared lengths strictly above the displayed lower endpoints. The upper bounds
use two opposite directional tests. A small rational shift makes the competing
slope nonnegative, so the upper bound covers all competing lengths.
-/

@[expose] public section

noncomputable section

namespace ConfidenceBalls.Contact.Diagnostic

open Real Set

def witnessH (f : Bool) : Sym := if f then
  ⟨2.7077234147095839,-0.9619299376576041,3.7593644619731311⟩
  else ⟨3.2111238106013482,-0.9619299370662719,3.1700176556438816⟩
def witnessB (f : Bool) : ℝ := if f then 9.91842660223709 else 8.47198938682446
def witnessAngle (f : Bool) : ℝ := if f then 0.984854815012572 else 0.984854815008062
def witnessRootLower (f : Bool) : ℝ := if f then 32.761885266361660 else 32.761885256529345

/-- Rationalized nominal normal, with a small positive shift on its diagonal. -/
def normal (f : Bool) : Sym := if f then
  ⟨0.12880436569722,0.11189982551500,-0.31857728201765⟩
  else ⟨-0.37296852529066,0.11189982551501,0.11002039570116⟩
def dualRatio : ℝ := 0.9978987665236
def shifted (f : Bool) (k : ℝ) : Sym :=
  ⟨precision.a+k*(normal f).a,precision.b+k*(normal f).b,precision.d+k*(normal f).d⟩
def nominalPrecision (f : Bool) : Sym := shifted f (-2)
def alternativePrecision (f : Bool) : Sym := shifted f (2/dualRatio)

def lowerEndpoint (f : Bool) : ℝ := if f then 3.14935336 else 2.91066820
def upperEndpoint (f : Bool) : ℝ := if f then 3.14935337 else 2.91066821
def excludedFrom (f : Bool) : ℝ := if f then 3.149353368 else 2.910668208

private def lowerLog (r : ℝ) : ℝ :=
  let t := (r-1)/(r+1)
  2*(t+t^3/3+t^5/5+t^7/7+t^9/9)

private theorem lowerLog_sound {r : ℝ} (hr : 1≤r) : lowerLog r ≤ log r := by
  let t := (r-1)/(r+1)
  have hd : 0<r+1 := by linarith
  have ht : 0≤t := div_nonneg (by linarith) hd.le
  have hs : t<1 := (div_lt_one hd).2 (by linarith)
  have eqn : (1+t)/(1-t)=r := by
    apply (div_eq_iff (by linarith : 1-t≠0)).2
    dsimp [t]; field_simp; ring
  have h := sum_range_le_log_div ht hs 5
  rw [eqn] at h
  norm_num [Finset.sum_range_succ] at h
  change 2*(t+t^3/3+t^5/5+t^7/7+t^9/9) ≤ log r
  linarith

private theorem logNegative {r y : ℝ} (hr : 0<r) (hy : 0≤y)
    (hc : r⁻¹ ≤ ∑ j ∈ Finset.range 9, y^j/(j.factorial:ℝ)) :
    -y ≤ log r := by
  have h := (log_le_iff_le_exp (inv_pos.2 hr)).2 (hc.trans (sum_le_exp_of_nonneg hy 9))
  rw [log_inv] at h
  linarith

private def ratioN (f : Bool) : ℝ :=
  (witnessH f).det/covariance.det*(1-(witnessAngle f)^2)
private def varianceRatio (f : Bool) : ℝ := z (witnessH f) (!f)/colDiag (!f)
private def ratioJ (f : Bool) : ℝ := (witnessH f).det/covariance.det/varianceRatio f

local macro "rational_data" : tactic => `(tactic|
  norm_num [lowerLog,ratioN,ratioJ,varianceRatio,witnessH,witnessB,witnessAngle,witnessRootLower,
    nominalPrecision,alternativePrecision,shifted,normal,dualRatio,lowerEndpoint,upperEndpoint,excludedFrom,
    slope,invForm,form,Sym.adj,Sym.det,covariance,precision,pairing,colX,colY,colDiag,z,
    Finset.sum_range_succ,Nat.factorial_succ])

private theorem primalLogs (f : Bool) :
    -0.0042695680 ≤ log (ratioN f) ∧ 0.1328037216 ≤ log (ratioJ f) := by
  constructor
  · apply logNegative (by cases f <;> rational_data) (by norm_num)
    cases f <;> rational_data
  · apply le_trans _ (lowerLog_sound (by cases f <;> rational_data))
    cases f <;> rational_data

private theorem primalNominal {f : Bool} (B rootLower : ℝ)
    (hs : rootLower ≤ √(B*z (witnessH f) f))
    (ar : (pairing precision (witnessH f)-2+B*colDiag f)/2 + 0.0042695680/2 -
      rootLower*witnessAngle f < 1) : nominal (witnessH f) f B < 1 := by
  have det : 0<(witnessH f).det/covariance.det := by cases f <;> rational_data
  have ht : witnessAngle f ∈ Ioo (-1:ℝ) 1 := by cases f <;> constructor <;> rational_data
  have ha : 0≤witnessAngle f := by cases f <;> rational_data
  have ht' : 0<1-(witnessAngle f)^2 := by cases f <;> rational_data
  have reward := Peak.angle_le (sqrt_nonneg (B*z (witnessH f) f)) ht
  have hlog := (primalLogs f).1
  unfold ratioN at hlog
  rw [log_mul det.ne' ht'.ne'] at hlog
  unfold nominal Angular.nominal central
  rw [envelopeAgrees]
  linarith only [reward, hlog, ar, mul_le_mul_of_nonneg_right hs ha]

theorem explicitFeasibility (f : Bool) : (witnessH f).Pos ∧ 0<witnessB f ∧
    nominal (witnessH f) f (witnessB f) < 1 ∧ competing (witnessH f) (!f) < 1 := by
  have hH : (witnessH f).Pos := by cases f <;> constructor <;> rational_data
  have hB : 0<witnessB f := by cases f <;> rational_data
  have det : 0<(witnessH f).det/covariance.det := div_pos hH.2 (by rational_data)
  have hl := primalLogs f
  refine ⟨hH,hB,?_,?_⟩
  · apply primalNominal _ (witnessRootLower f)
    · apply le_sqrt_of_sq_le
      cases f <;> rational_data
    · cases f <;> rational_data
  · have hv : 1<varianceRatio f := by cases f <;> rational_data
    have hlog := hl.2
    unfold ratioJ at hlog
    rw [log_div det.ne' (by linarith : varianceRatio f≠0)] at hlog
    have ar : (pairing precision (witnessH f)-1-varianceRatio f-0.1328037216)/2 < 1 := by
      cases f <;> rational_data
    change central (witnessH f)-Angular.positiveCost 1 (varianceRatio f) < 1
    rw [Angular.positiveCost,ite_eq_left hv,div_one,one_mul]
    unfold central
    linarith

private theorem dualData (f : Bool) :
    (nominalPrecision f).Pos ∧ (alternativePrecision f).Pos ∧
    0<slope (nominalPrecision f) f ∧ 0≤slope (alternativePrecision f) (!f) ∧
    0.0042695677 ≤ log (covariance.det*(nominalPrecision f).det) ∧
    -0.1328037218 ≤ log (covariance.det*(alternativePrecision f).det) := by
  refine ⟨⟨by cases f <;> rational_data,by cases f <;> rational_data⟩,
    ⟨by cases f <;> rational_data,by cases f <;> rational_data⟩,
    by cases f <;> rational_data,by cases f <;> rational_data,?_,?_⟩
  · apply le_trans _ (lowerLog_sound (by cases f <;> rational_data))
    cases f <;> rational_data
  · apply logNegative (by cases f <;> rational_data) (by norm_num)
    cases f <;> rational_data

private theorem balance (f : Bool) (H : Sym) :
    pairing precision H-pairing (nominalPrecision f) H+
      dualRatio*(pairing precision H-pairing (alternativePrecision f) H)=0 := by
  norm_num [nominalPrecision,alternativePrecision,shifted,dualRatio,pairing]
  ring

/-- Every length at or above the indicated threshold is infeasible for all
positive definite diagnostics and every competing nuisance length. -/
theorem exclusion (f : Bool) {B : ℝ} (hB : (excludedFrom f)^2 ≤ B) : B ∉ feasible f := by
  rintro ⟨hb,H,hh,hn,hj⟩
  obtain ⟨hW,hV,hs,hs',lN,lJ⟩ := dualData f
  have h1 := (directionalSupport hh hW f hb).trans hn
  have h2 := (competingSupport hh hV (!f) hs').trans hj
  have hw : 0<dualRatio := by norm_num [dualRatio]
  have fixed : 1+dualRatio < 0.0042695677/2+dualRatio*(-0.1328037218)/2+
      (excludedFrom f)^2*slope (nominalPrecision f) f := by cases f <;> rational_data
  nlinarith only [h1, mul_le_mul_of_nonneg_left h2 hw.le, balance f H,lN,
    mul_le_mul_of_nonneg_left lJ hw.le, fixed, mul_le_mul_of_nonneg_right hB hs.le]

/-- Brackets the supremum defining the contact. Both inequalities are strict. -/
theorem contactBracket (f : Bool) : lowerEndpoint f < contact f ∧ contact f < upperEndpoint f := by
  obtain ⟨hh,hp,hn,hj⟩ := explicitFeasibility f
  have mem : witnessB f ∈ feasible f := ⟨hp.le,witnessH f,hh,hn.le,hj.le⟩
  have upper : ∀ b ∈ feasible f, b ≤ (excludedFrom f)^2 := by
    intro b hb
    exact le_of_lt (lt_of_not_ge (fun large ↦ exclusion f large hb))
  have hl : witnessB f ≤ sSup (feasible f) := le_csSup ⟨_,upper⟩ mem
  have hu : sSup (feasible f) ≤ (excludedFrom f)^2 := csSup_le ⟨_,mem⟩ upper
  have e : excludedFrom f < upperEndpoint f := by cases f <;> rational_data
  have lo : lowerEndpoint f^2 < witnessB f := by cases f <;> rational_data
  have hlo : 0≤lowerEndpoint f := by cases f <;> rational_data
  have he : 0≤excludedFrom f := by cases f <;> rational_data
  unfold contact
  constructor
  · simpa [sqrt_sq hlo] using sqrt_lt_sqrt (sq_nonneg _) (lo.trans_le hl)
  · exact (sqrt_le_sqrt hu).trans_lt (by rwa [sqrt_sq he])

/-- The displayed lower endpoint itself has the same explicit diagnostic
witness; every length at or beyond the displayed upper endpoint is excluded. -/
theorem endpointWitnesses (f : Bool) :
    (lowerEndpoint f)^2 ∈ feasible f ∧ ∀ B ≥ (upperEndpoint f)^2, B ∉ feasible f := by
  have hw := explicitFeasibility f
  constructor
  · refine ⟨sq_nonneg _,witnessH f,hw.1,?_,hw.2.2.2.le⟩
    apply le_of_lt
    let x : ℝ := if f then 32.761885239781676 else 32.761885224948387
    apply primalNominal _ x
    · apply le_sqrt_of_sq_le
      cases f <;> dsimp [x] <;> rational_data
    · cases f <;> dsimp [x] <;> rational_data
  · intro B hB
    apply exclusion f
    exact (show (excludedFrom f)^2 ≤ (upperEndpoint f)^2 by cases f <;> rational_data).trans hB

theorem registryOne : (3.14935336 : ℝ)<contact true ∧ contact true<3.14935337 := contactBracket true
theorem registryTwo : (2.91066820 : ℝ)<contact false ∧ contact false<2.91066821 := contactBracket false

/-- Both reported magnitudes are calculated with the entire positive-definite
matrix cone and a separate, unrestricted competing length. -/
theorem matrixContactIntervals :
    √(sSup (matrixFeasible true)) ∈ Ioo (3.14935336:ℝ) 3.14935337 ∧
    √(sSup (matrixFeasible false)) ∈ Ioo (2.91066820:ℝ) 2.91066821 := by
  rw [← feasible_eq_matrixFeasible,← feasible_eq_matrixFeasible]
  exact ⟨registryOne,registryTwo⟩

end ConfidenceBalls.Contact.Diagnostic
