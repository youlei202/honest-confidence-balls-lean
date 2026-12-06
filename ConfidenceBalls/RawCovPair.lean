module

public import ConfidenceBalls.RawCovScalar

/-! Pair differences estimate a covariance direction without knowing its
mean. The raw first and (1+β)-moments used by the robust covariance pilot
are obtained under the actual product law. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

noncomputable section

def pairSquare {Ω : Type*} (f : Ω→ℝ) (z : Ω×Ω) := (f z.1-f z.2)^2/2

theorem pair_expectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω→ℝ} (hf : MemLp f 2 P) :
    Integrable (pairSquare f) (P.prod P) ∧ (∫ z,pairSquare f z ∂P.prod P)=variance f P := by
  let Q := P.prod P
  have ha : MemLp (fun z : Ω×Ω => f z.1) 2 Q := hf.comp_measurePreserving measurePreserving_fst
  have hb : MemLp (fun z : Ω×Ω => f z.2) 2 Q := hf.comp_measurePreserving measurePreserving_snd
  have hI : Integrable (pairSquare f) Q := (ha.sub hb).integrable_sq.div_const _
  have hab : Integrable (fun z : Ω×Ω => f z.1*f z.2) Q := ha.integrable_mul hb
  have hsum : Integrable (fun z : Ω×Ω => f z.1^2+f z.2^2) Q := ha.integrable_sq.add hb.integrable_sq
  refine ⟨hI,?_⟩
  have hE (z : Ω×Ω) : pairSquare f z=(f z.1^2+f z.2^2-2*(f z.1*f z.2))/2 := by dsimp [pairSquare];ring
  simp_rw [hE]
  rw [integral_div,integral_sub hsum (hab.const_mul _),integral_add ha.integrable_sq hb.integrable_sq,
    integral_const_mul,integral_prod_mul f f,integral_fun_fst (fun x => f x^2),integral_fun_snd (fun x => f x^2),
    probReal_univ,one_smul,variance_eq_sub hf]
  change ((∫ x,f x^2 ∂P)+(∫ x,f x^2 ∂P)-2*((∫ x,f x ∂P)*(∫ x,f x ∂P)))/2=
    (∫ x,f x^2 ∂P)-(∫ x,f x ∂P)^2
  ring

private theorem abs_lower_power {q r x : ℝ} (hr : 0≤r) (hq : r≤q) :
    |x|^r≤1+|x|^q := by
  rcases le_total |x| 1 with h|h
  · have hh := rpow_le_rpow (abs_nonneg _) h hr
    rw [one_rpow] at hh
    linarith [rpow_nonneg (abs_nonneg x) q]
  · linarith only [rpow_le_rpow_of_exponent_le h hq,(zero_le_one : (0:ℝ)≤1)]

private theorem pair_power {β : ℝ} (hβ : 0<β) (x y : ℝ) :
    ((x-y)^2/2)^(1+β)≤2^(2+2*β)*(|x|^(2+2*β)+|y|^(2+2*β)) := by
  let r := 2+2*β
  let z := max |x| |y|
  have hr : 0≤r := by dsimp [r];linarith
  have hz : 0≤z := (abs_nonneg _).trans (le_max_left _ _)
  have he : |x-y|≤2*z := by linarith only [abs_sub x y,le_max_left |x| |y|,le_max_right |x| |y|]
  have hs : ((x-y)^2/2)^(1+β)≤((x-y)^2)^(1+β) :=
    rpow_le_rpow (by positivity) (by linarith [sq_nonneg (x-y)]) (by linarith)
  apply hs.trans
  rw [← sq_abs,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _)]
  norm_cast
  rw [show (2:ℝ)*(1+β)=r by dsimp [r];ring]
  have H := rpow_le_rpow (abs_nonneg _) he hr
  rw [mul_rpow (by norm_num) hz] at H
  apply H.trans (mul_le_mul_of_nonneg_left _ (rpow_nonneg (by norm_num) r))
  rcases le_total |x| |y| with hh|hh
  · rw [show z=|y| from max_eq_right hh]
    exact le_add_of_nonneg_left (rpow_nonneg (abs_nonneg _) _)
  · rw [show z=|x| from max_eq_left hh]
    exact le_add_of_nonneg_right (rpow_nonneg (abs_nonneg _) _)

theorem pair_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω→ℝ} (hf : Measurable f) {m β q K : ℝ} (hβ : 0<β) (hq : 2+2*β≤q)
    (hI : Integrable (fun x => |f x-m|^q) P) (hM : ∫ x,|f x-m|^q ∂P≤K) :
    Integrable (fun z => pairSquare f z^(1+β)) (P.prod P) ∧
      (∫ z,pairSquare f z^(1+β) ∂P.prod P)≤2^(2+2*β)*(2*(1+K)) := by
  let r := 2+2*β
  let g x := |f x-m|^r
  have hr : 0≤r := by dsimp [r];linarith
  have hg (x : Ω) : g x≤1+|f x-m|^q := abs_lower_power hr hq
  have hI' : Integrable (fun x => 1+|f x-m|^q) P := (integrable_const _).add hI
  have hIg : Integrable g P := hI'.mono' (by dsimp [g];fun_prop)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) r)];exact hg x)
  have hG := integral_mono hIg hI' hg
  rw [integral_add (integrable_const _) hI,integral_const,probReal_univ,one_smul] at hG
  let D (z : Ω×Ω) := (2:ℝ)^r*(g z.1+g z.2)
  have hD : Integrable D (P.prod P) := ((hIg.comp_fst P).add (hIg.comp_snd P)).const_mul _
  have hpoint (z : Ω×Ω) : pairSquare f z^(1+β)≤D z := by
    have H := pair_power hβ (f z.1-m) (f z.2-m)
    rw [sub_sub_sub_cancel_right] at H
    exact H
  have H : Integrable (fun z => pairSquare f z^(1+β)) (P.prod P) := hD.mono'
    (by unfold pairSquare;fun_prop) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (by unfold pairSquare;positivity) _)];exact hpoint z)
  refine ⟨H,(integral_mono H hD hpoint).trans ?_⟩
  dsimp only [D]
  rw [integral_const_mul,integral_add (hIg.comp_fst P) (hIg.comp_snd P),integral_fun_fst g,integral_fun_snd g,probReal_univ,one_smul]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (by norm_num) r)
  linarith only [hG,hM]

end
end ConfidenceBalls.Raw
