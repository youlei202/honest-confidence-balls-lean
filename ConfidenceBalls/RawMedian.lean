module

public import ConfidenceBalls.RawObserved
public import Mathlib.MeasureTheory.Order.Lattice
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A measurable median of independent block estimates and its explicit
exponential failure bound, used for the preliminary center and shape pilots. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

abbrev MajoritySubset (k : ℕ) := {S : Finset (Fin (2*k+1)) // S.card=k+1}

instance (k : ℕ) : Nonempty (MajoritySubset k) := by
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (2*k+1)))) (n := k+1)
    (by simp;omega)
  exact ⟨⟨S,hs⟩⟩

theorem half_nonempty {k : ℕ} (S : MajoritySubset k) : S.1.Nonempty :=
  Finset.card_pos.mp (by rw [S.2];omega)

def blockMedian (k : ℕ) (x : Fin (2*k+1)→ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty (fun S : MajoritySubset k => S.1.sup' (half_nonempty S) x)

theorem measurable_blockMedian (k : ℕ) : Measurable (blockMedian k) := by
  apply Continuous.measurable
  unfold blockMedian
  apply Continuous.finset_inf'_apply
  intro S _
  exact Continuous.finset_sup'_apply (half_nonempty S) (fun i _ => continuous_apply i)

private theorem half_meets {k : ℕ} (S T : MajoritySubset k) : ∃ i∈S.1, i∈T.1 := by
  by_contra! h
  have hh := Finset.disjoint_left.mpr h
  have H := Finset.card_le_univ (S.1∪T.1)
  rw [Finset.card_union_of_disjoint hh,S.2,T.2,Fintype.card_fin] at H
  omega

private theorem median_good {k : ℕ} (x : Fin (2*k+1)→ℝ) (S : MajoritySubset k) {m r : ℝ}
    (h : ∀ i∈S.1, |x i-m|≤r) : |blockMedian k x-m|≤r := by
  have hU : blockMedian k x≤m+r := by
    exact (Finset.inf'_le (fun T : MajoritySubset k => T.1.sup' (half_nonempty T) x) (Finset.mem_univ S)).trans (Finset.sup'_le (half_nonempty S) x fun i hi => by linarith [(abs_le.mp (h i hi)).2])
  have hL : m-r≤blockMedian k x := by
    apply Finset.le_inf'
    intro T _
    obtain ⟨i,hi,hi'⟩ := half_meets S T
    exact (by linarith [(abs_le.mp (h i hi)).1] : m-r≤x i).trans (Finset.le_sup' x hi')
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem bad_half {k : ℕ} (x : Fin (2*k+1)→ℝ) {m r : ℝ} (h : r < |blockMedian k x-m|) :
    ∃ S : MajoritySubset k, ∀ i∈S.1, r < |x i-m| := by
  classical
  let B := Finset.univ.filter (fun i => r < |x i-m|)
  have hh : k+1≤B.card := by
    by_contra! h'
    have hc := Finset.card_add_card_compl B
    rw [Fintype.card_fin] at hc
    obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq (s := Bᶜ) (n := k+1) (by omega)
    have hgood : ∀ i∈S, |x i-m|≤r := by
      intro i hi
      have hh := Finset.mem_compl.mp (hS hi)
      simpa [B] using hh
    exact h.not_ge (median_good x ⟨S,hs⟩ hgood)
  obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq hh
  exact ⟨⟨S,hc⟩,fun i hi => (Finset.mem_filter.mp (hS hi)).2⟩

/-- If a block estimator fails with probability at most ε, the median
of 2k+1 independent blocks fails with probability at most 2^(2k+1) ε^(k+1).
The underlying row/block space is arbitrary. -/
theorem median_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℕ) (f : Ω→ℝ) {m r : ℝ} {ε : ℝ≥0∞}
    (h : P {x | r < |f x-m|}≤ε) :
    Measure.pi (fun _ : Fin (2*k+1) => P) {w | r < |blockMedian k (fun i => f (w i))-m|} ≤
      (2:ℝ≥0∞)^(2*k+1)*ε^(k+1) := by
  classical
  let A := {x | r < |f x-m|}
  let μ := Measure.pi (fun _ : Fin (2*k+1) => P)
  let F (S : MajoritySubset k) := (S.1 : Set (Fin (2*k+1))).pi (fun _ => A)
  have he (S : MajoritySubset k) : μ (F S)=(P A)^(k+1) := by simp [μ,F,Measure.pi_pi_finset,S.2]
  have hsub : {w | r < |blockMedian k (fun i => f (w i))-m|} ⊆ ⋃ S : MajoritySubset k,F S := by
    intro w hw
    obtain ⟨S,hh⟩ := bad_half _ hw
    exact Set.mem_iUnion.mpr ⟨S,hh⟩
  apply (measure_mono hsub).trans ((measure_iUnion_fintype_le μ F).trans ?_)
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hcard := Fintype.card_le_of_injective (fun S : MajoritySubset k => S.val) Subtype.val_injective
  rw [Fintype.card_finset,Fintype.card_fin] at hcard
  exact mul_le_mul' (by exact_mod_cast hcard) (pow_le_pow_left' h _)

/-- A 1/16 block error gives a median error bounded by exp(-k). -/
theorem median_exponential {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℕ) (f : Ω→ℝ) {m r : ℝ} (h : P {x | r < |f x-m|}≤ENNReal.ofReal (1/16)) :
    Measure.pi (fun _ : Fin (2*k+1) => P) {w | r < |blockMedian k (fun i => f (w i))-m|} ≤
      ENNReal.ofReal (exp (-(k:ℝ))) := by
  apply (median_tail P k f h).trans
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [pow_add,pow_mul,pow_add,show -(k:ℝ)=(k:ℝ)*(-1) by ring,exp_nat_mul,exp_neg]
  have hh : (1:ℝ)/4≤(exp 1)⁻¹ := by
    rw [← one_div,one_div_le_one_div (by positivity) (by positivity)]
    linarith [Real.exp_one_lt_three]
  have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) hh k
  calc
    _=(1/8:ℝ)*(1/4)^k := by
      rw [show (1/4:ℝ)=2^2*(1/16) by norm_num,mul_pow]
      ring
    _≤1*(1/4:ℝ)^k := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _≤_ := by simpa using H

end
end ConfidenceBalls.Raw
