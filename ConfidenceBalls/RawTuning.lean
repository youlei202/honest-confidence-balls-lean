module

public import ConfidenceBalls.RawPolyComparison

/-! Explicit threshold choices under the two sample-size assumptions for
the polynomial class and their exact finite-index balancing identities. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

def tuningPower (ν : ℝ) := (ν+2)/(4*(1+ν))
def frequencyPower (ν : ℝ) := ν/(2*(1+ν))
def weakGap (ν p N L : ℝ) := L*p^(1+1/ν)/N
def strongGap (ν N L : ℝ) := L^(10+11/ν)/N

def weakTuning (ν p N L : ℝ) := exp (log p/(2*ν)-tuningPower ν*log (weakGap ν p N L))
def strongTuning (ν N L : ℝ) := exp (11*log L/(2*ν)-tuningPower ν*log (strongGap ν N L))

theorem weak_tuning {ν p N L : ℝ} (hν : 0<ν) (hp : 1≤p) (hN : 0<N) (hL : 0<L)
    (hgap : weakGap ν p N L≤1) :
    let T := weakTuning ν p N L
    let x := weakGap ν p N L
    1≤T ∧ T^2*p*L/N=x^(frequencyPower ν) ∧ √(N/L)*T^(1-(2+ν))=x^(ν/4) ∧
      T^(2-(2+ν))≤x^(ν*tuningPower ν) := by
  let T := weakTuning ν p N L
  let x := weakGap ν p N L
  have hp0 := zero_lt_one.trans_le hp
  have hv : 0<1+ν := by linarith
  have hx : 0<x := div_pos (mul_pos hL (rpow_pos_of_pos hp0 _)) hN
  have ht : 0<T := exp_pos _
  have hxlog : log x=log L+(1+1/ν)*log p-log N := by
    dsimp [x,weakGap]
    rw [log_div (mul_pos hL (rpow_pos_of_pos hp0 _)).ne' hN.ne',log_mul hL.ne' (rpow_pos_of_pos hp0 _).ne',log_rpow hp0]
  have htlog : log T=log p/(2*ν)-tuningPower ν*log x := log_exp _
  have hf : 0<tuningPower ν := by dsimp [tuningPower];positivity
  have h1 : 1≤T := by
    apply one_le_exp
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hf.le (log_nonpos hx.le hgap)).trans
      (div_nonneg (log_nonneg hp) (by positivity)))
  refine ⟨h1,?_,?_,?_⟩
  · apply log_injOn_pos (div_pos (mul_pos (mul_pos (pow_pos ht 2) hp0) hL) hN) (rpow_pos_of_pos hx _)
    rw [log_div (mul_pos (mul_pos (pow_pos ht 2) hp0) hL).ne' hN.ne',
      log_mul (mul_pos (pow_pos ht 2) hp0).ne' hL.ne',log_mul (pow_pos ht 2).ne' hp0.ne',
      log_pow,log_rpow hx,htlog,hxlog]
    dsimp [tuningPower,frequencyPower]
    field_simp [hν.ne',hv.ne']
    ring
  · apply log_injOn_pos (mul_pos (sqrt_pos.2 (div_pos hN hL)) (rpow_pos_of_pos ht _)) (rpow_pos_of_pos hx _)
    rw [log_mul (sqrt_pos.2 (div_pos hN hL)).ne' (rpow_pos_of_pos ht _).ne',log_sqrt (div_pos hN hL).le,
      log_div hN.ne' hL.ne',log_rpow ht,log_rpow hx,htlog,hxlog]
    dsimp [tuningPower]
    field_simp [hν.ne',hv.ne']
    ring
  · apply (log_le_log_iff (rpow_pos_of_pos ht _) (rpow_pos_of_pos hx _)).1
    rw [log_rpow ht,log_rpow hx,htlog]
    have hh := div_nonneg (log_nonneg hp) (by positivity : 0≤2*ν)
    nlinarith only [mul_nonneg hν.le hh]

theorem strong_tuning {ν N L : ℝ} (hν : 0<ν) (hN : 0<N) (hL : 1≤L)
    (hgap : strongGap ν N L≤1) :
    let T := strongTuning ν N L
    let x := strongGap ν N L
    1≤T ∧ T^2*L^10/N=x^(frequencyPower ν) ∧ √(N*L)*T^(1-(2+ν))=x^(ν/4) ∧
      L*T^(2-(2+ν))≤x^(ν*tuningPower ν) := by
  let T := strongTuning ν N L
  let x := strongGap ν N L
  have hl := zero_lt_one.trans_le hL
  have hv : 0<1+ν := by linarith
  have hx : 0<x := div_pos (rpow_pos_of_pos hl _) hN
  have ht : 0<T := exp_pos _
  have hxlog : log x=(10+11/ν)*log L-log N := by
    dsimp [x,strongGap]
    rw [log_div (rpow_pos_of_pos hl _).ne' hN.ne',log_rpow hl]
  have htlog : log T=11*log L/(2*ν)-tuningPower ν*log x := log_exp _
  have hf : 0<tuningPower ν := by dsimp [tuningPower];positivity
  have h1 : 1≤T := by
    apply one_le_exp
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hf.le (log_nonpos hx.le hgap)).trans
      (div_nonneg (mul_nonneg (by norm_num) (log_nonneg hL)) (by positivity)))
  refine ⟨h1,?_,?_,?_⟩
  · apply log_injOn_pos (div_pos (mul_pos (pow_pos ht 2) (pow_pos hl 10)) hN) (rpow_pos_of_pos hx _)
    rw [log_div (mul_pos (pow_pos ht 2) (pow_pos hl 10)).ne' hN.ne',
      log_mul (pow_pos ht 2).ne' (pow_pos hl 10).ne',log_pow,log_pow,log_rpow hx,htlog,hxlog]
    dsimp [tuningPower,frequencyPower]
    field_simp [hν.ne',hv.ne']
    ring
  · apply log_injOn_pos (mul_pos (sqrt_pos.2 (mul_pos hN hl)) (rpow_pos_of_pos ht _)) (rpow_pos_of_pos hx _)
    rw [log_mul (sqrt_pos.2 (mul_pos hN hl)).ne' (rpow_pos_of_pos ht _).ne',log_sqrt (mul_pos hN hl).le,
      log_mul hN.ne' hl.ne',log_rpow ht,log_rpow hx,htlog,hxlog]
    dsimp [tuningPower]
    field_simp [hν.ne',hv.ne']
    ring
  · apply (log_le_log_iff (mul_pos hl (rpow_pos_of_pos ht _)) (rpow_pos_of_pos hx _)).1
    rw [log_mul hl.ne' (rpow_pos_of_pos ht _).ne',log_rpow ht,log_rpow hx,htlog]
    have hh : ν*(11*log L/(2*ν))=11*log L/2 := by field_simp
    nlinarith only [hh,log_nonneg hL]

end
end ConfidenceBalls.Raw
