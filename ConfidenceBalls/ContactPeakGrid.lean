module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! Exact continuum interpolation from 400 midpoint bounds for a concave quadratic. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

/-- The extra cost of rounding an interior vertex of curvature `D ≤ 19` is
at most `19/640000`. The hypotheses at the two endpoints also cover monotone
quadratics and a linear or constant loss. -/
theorem quadraticGrid {A B D M : ℝ} (hd : 0 ≤ D) (hD : D ≤ 19)
    (end₀ : A ≤ M) (end₁ : A+B-D ≤ M)
    (mid : ∀ i : Fin 400, let t := (2*(i:ℝ)+1)/800
      A+B*t-D*t^2+19/640000 ≤ M) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    A+B*p-D*p^2 ≤ M := by
  by_cases left : B ≤ 0
  · nlinarith only [end₀,mul_nonpos_of_nonpos_of_nonneg left hp.1,mul_nonneg hd (sq_nonneg p)]
  by_cases right : 2*D ≤ B
  · have hb : 0 ≤ B-D*(1+p) := by nlinarith [mul_nonneg hd (sub_nonneg.2 hp.2)]
    nlinarith only [end₁,mul_nonneg (sub_nonneg.2 hp.2) hb]
  push Not at left right
  have pos : 0 < D := by linarith
  let v := B/(2*D)
  have v0 : 0 < v := div_pos left (by positivity)
  have v1 : v < 1 := (div_lt_one (by positivity)).2 right
  have beq : B = 2*D*v := by dsimp [v]; field_simp
  let i := ⌊400*v⌋₊
  have ilow : (i:ℝ) ≤ 400*v := Nat.floor_le (by positivity)
  have ihigh : 400*v < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have small : i < 400 := by
    exact_mod_cast (show (i:ℝ) < 400 by linarith)
  let t := (2*(i:ℝ)+1)/800
  have lm : A+B*t-D*t^2+19/640000 ≤ M := mid ⟨i,small⟩
  have err1 : -(1/800 : ℝ) ≤ v-t := by dsimp [t]; linarith
  have err2 : v-t ≤ 1/800 := by dsimp [t]; linarith
  have err : (v-t)^2 ≤ (1/800 : ℝ)^2 := by
    nlinarith only [mul_nonneg (show 0≤1/800+(v-t) by linarith) (sub_nonneg.2 err2)]
  have hb : D*(v-t)^2 ≤ 19*(1/800 : ℝ)^2 := mul_le_mul hD err (sq_nonneg _) (by norm_num)
  rw [beq] at lm ⊢
  nlinarith only [lm,hb,mul_nonneg hd (sq_nonneg (p-v))]

end ConfidenceBalls.Contact.Peak.Upper
