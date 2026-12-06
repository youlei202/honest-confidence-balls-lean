module

public import ConfidenceBalls.RawBlockMean

/-! A coordinatewise median of block means localizes the whole vector
with exponentially small failure using O(dL) rows. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

noncomputable section

def centerPilot {d : ℕ} (m k : ℕ) (x : Fin (2*k+1)→Fin m→V d) : V d :=
  WithLp.toLp 2 (fun j => medianMean m k (fun y : V d => y j) x)

theorem measurable_centerPilot {d : ℕ} (m k : ℕ) : Measurable (centerPilot (d := d) m k) := by
  let f (z : Fin (2*k+1)→Fin m→V d) (j : Fin d) := medianMean m k (fun y : V d => y j) z
  have H : Measurable f := Measurable.of_eval fun j => measurable_medianMean m k (by fun_prop)
  exact (by fun_prop : Measurable (@WithLp.toLp 2 (Fin d→ℝ))).comp H

theorem centerPilot_failure {d m : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    (hd : 0<d) (hm : 0<m) (k : ℕ) (m₀ : V d) {S : ℝ}
    (hmem : ∀j : Fin d, MemLp (fun x : V d => x j) 2 P)
    (hmean : ∀j : Fin d, ∫ x : V d, x j ∂P=m₀ j)
    (hvar : ∀j : Fin d, variance (fun x : V d => x j) P≤S)
    (hsize : 16*S*(d:ℝ)≤m) :
    pilotLaw P m k {x | 1<‖centerPilot m k x-m₀‖}≤(d:ℝ≥0∞)*ENNReal.ofReal (exp (-(k:ℝ))) := by
  let a := 1/√(d:ℝ)
  let A (j : Fin d) := {w : Fin (2*k+1)→Fin m→V d | a < |medianMean m k (fun y : V d => y j) w-m₀ j|}
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have ha : 0<a := by dsimp [a];positivity
  have hh (j : Fin d) : pilotLaw P m k (A j)≤ENNReal.ofReal (exp (-(k:ℝ))) := by
    have H := medianMean_tail P hm k _ (hmem j) ha (by
      dsimp [a]
      rw [div_pow,sq_sqrt hd'.le,one_pow,mul_one_div,le_div_iff₀ hd']
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hvar j) (by norm_num : (0:ℝ)≤16)) hd'.le).trans hsize)
    rw [hmean j] at H
    exact H
  have hsub : {x : Fin (2*k+1)→Fin m→V d | 1<‖centerPilot m k x-m₀‖}⊆⋃j,A j := by
    intro x hx
    by_contra H
    have hbound (j : Fin d) : |(centerPilot m k x-m₀) j|≤a := by
      exact le_of_not_gt (fun h => H (Set.mem_iUnion.mpr ⟨j,h⟩))
    have hg := Finset.sum_le_sum (s := Finset.univ) (fun j _ => pow_le_pow_left₀ (abs_nonneg _) (hbound j) 2)
    simp only [sq_abs,← EuclideanSpace.real_norm_sq_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hg
    have he : (d:ℝ)*a^2=1 := by dsimp [a];rw [div_pow,sq_sqrt hd'.le];field_simp
    rw [he] at hg
    change 1<‖centerPilot m k x-m₀‖ at hx
    nlinarith only [hg,hx,sq_nonneg (‖centerPilot m k x-m₀‖-1)]
  apply (measure_mono hsub).trans ((measure_iUnion_fintype_le _ A).trans ?_)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hh j)

/-- Set k at least 5L+log d to get an exp(-5L) exceptional probability
for the actual random preliminary center. -/
theorem centerPilot_exponential {d m : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    (hd : 0<d) (hm : 0<m) (k : ℕ) (m₀ : V d) {S L : ℝ}
    (hmem : ∀j : Fin d, MemLp (fun x : V d => x j) 2 P)
    (hmean : ∀j : Fin d, ∫ x : V d, x j ∂P=m₀ j)
    (hvar : ∀j : Fin d, variance (fun x : V d => x j) P≤S)
    (hsize : 16*S*(d:ℝ)≤m) (hk : 5*L+log (d:ℝ)≤k) :
    pilotLaw P m k {x | 1<‖centerPilot m k x-m₀‖}≤ENNReal.ofReal (exp (-5*L)) := by
  apply (centerPilot_failure P hd hm k m₀ hmem hmean hvar hsize).trans
  rw [← ENNReal.ofReal_natCast d,← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
  apply ENNReal.ofReal_le_ofReal
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  calc
    _=exp (log (d:ℝ)-(k:ℝ)) := by rw [sub_eq_add_neg,exp_add,exp_log hd']
    _≤_ := exp_le_exp.mpr (by linarith only [hk])

end
end ConfidenceBalls.Raw
