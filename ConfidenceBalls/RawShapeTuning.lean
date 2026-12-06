module

public import ConfidenceBalls.RawShape
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Explicit sample allocation for estimating the repeated study
covariance. A fixed number of directions costs no factor proportional
to the dimension of the stacked vector. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

def covBlocks (L : ℝ) : ℕ := ⌈5*L+log 12⌉₊+1
def covLength (β K T : ℝ) : ℕ := ⌈16*pairMomentConstant β K*T^(1+β)⌉₊+1
def covRows (β K T L : ℝ) := 2*(2*covBlocks L+1)*covLength β K T
def covError (β K T : ℝ) := 3*(1+pairMomentConstant β K)*T^(-β)/2

theorem covConstant_nonneg {K : ℝ} (β : ℝ) (hK : 0≤K) : 0≤pairMomentConstant β K := by
  unfold pairMomentConstant
  positivity

theorem covLength_size {β K T : ℝ} (hT : 0<T) :
    16*(T^(1-β)*pairMomentConstant β K)≤(covLength β K T:ℝ)*(T^(-β))^2 := by
  have hh : 16*pairMomentConstant β K*T^(1+β)≤(covLength β K T:ℝ) := by
    exact (Nat.le_ceil _).trans (by unfold covLength;exact_mod_cast Nat.le_succ _)
  have he : T^(1+β)*(T^(-β))^2=T^(1-β) := by
    rw [← rpow_natCast,← rpow_mul hT.le,← rpow_add hT]
    congr 1;norm_num;ring
  have h := mul_le_mul_of_nonneg_right hh (sq_nonneg (T^(-β)))
  rwa [mul_assoc (16*pairMomentConstant β K),he,mul_assoc,mul_comm (pairMomentConstant β K)] at h

theorem three_study_shape {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 3→Ω→ℝ) (hX : ∀j,Measurable (X j)) (hX₂ : ∀j,MemLp (X j) 2 P)
    (μ : ShapeDirections 3→ℝ) {β q K T L : ℝ} (hβ : 0<β) (hβ' : β≤1) (hq : 2+2*β≤q)
    (hT : 0<T) (hi : ∀j,Integrable (fun x => |studyDirection X j x-μ j|^q) P)
    (hM : ∀j,∫ x,|studyDirection X j x-μ j|^q ∂P≤K) :
    let m := covLength β K T
    let k := covBlocks L
    pilotLaw (P.prod P) m k {x | ∃i j,covError β K T < |shapePilot m k T X x i j-covariance (X i) (X j) P|}≤
      ENNReal.ofReal (exp (-5*L)) := by
  let m := covLength β K T
  let k := covBlocks L
  have hm : 0<m := by dsimp [m,covLength];omega
  have HH := shapePilot_entries P hm k X hX hX₂ μ hβ hβ' hq hT (rpow_pos_of_pos hT (-β)) hi hM (covLength_size hT)
  have he : 3*(T^(-β)+T^(-β)*pairMomentConstant β K)/2=covError β K T := by dsimp [covError];ring
  dsimp only at HH
  rw [he] at HH
  apply HH.trans
  have hk : 5*L+log 12≤(k:ℝ) := (Nat.le_ceil _).trans (by dsimp [k,covBlocks];exact_mod_cast Nat.le_succ _)
  norm_num only [Nat.cast_ofNat]
  rw [show (12:ℝ≥0∞)=ENNReal.ofReal 12 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤12)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _=exp (log 12-(k:ℝ)) := by rw [sub_eq_add_neg,exp_add,exp_log (by norm_num : (0:ℝ)<12)]
    _≤_ := exp_le_exp.mpr (by linarith only [hk])

theorem covRows_bound {β K T L : ℝ} (hβ : 0<β) (hK : 0≤K) (hT : 1≤T) (hL : 1≤L) :
    (covRows β K T L:ℝ)≤4*(8+log 12)*(16*pairMomentConstant β K+2)*L*T^(1+β) := by
  let C := pairMomentConstant β K
  have hC := covConstant_nonneg β hK
  have hp := one_le_rpow hT (by linarith only [hβ] : 0≤1+β)
  have hlog := log_nonneg (by norm_num : (1:ℝ)≤12)
  have hM : (covLength β K T:ℝ)≤(16*C+2)*T^(1+β) := by
    unfold covLength
    push_cast
    have hh := Nat.ceil_lt_add_one (by positivity : 0≤16*pairMomentConstant β K*T^(1+β))
    dsimp [C];linarith only [hh,hp]
  have hk : (2*(covBlocks L:ℝ)+1)≤2*(8+log 12)*L := by
    unfold covBlocks
    push_cast
    have hh := Nat.ceil_lt_add_one (by positivity : 0≤5*L+log 12)
    nlinarith only [hh,hL,mul_nonneg hlog (sub_nonneg.mpr hL)]
  have H := mul_le_mul hk hM (Nat.cast_nonneg _) (by positivity)
  unfold covRows
  push_cast
  dsimp [C] at H
  linarith only [H]

end
end ConfidenceBalls.Raw
