module

public import ConfidenceBalls.TraceCriterionHigh
public import Mathlib.Topology.Order.LiminfLimsup

/-! Compactness and quantile comparisons used to state the trace criterion
for arbitrary changing sequences of Gaussian experiments. -/

@[expose] public section

namespace ConfidenceBalls.TraceCriterion

open Filter Real Matrix Set TraceGaussian TraceQuantile
open scoped ENNReal Topology

noncomputable section

/-- All four bounds are only eventual, allowing arbitrary initial indices. -/
theorem fraction_iff (r w : ℕ → ℝ)
    (hr₀ : ∀ᶠ n in atTop, 0≤r n) (hr₁ : ∀ᶠ n in atTop, r n≤1)
    (hw₀ : ∀ᶠ n in atTop, 0≤w n) (hw₁ : ∀ᶠ n in atTop, w n≤1)
    (hgain : ∀ α, 0<α → α≤1 → (∀ᶠ n in atTop, α≤r n) →
      ∃ c<1, ∀ᶠ n in atTop, w n≤c)
    (hvan : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → Tendsto (r ∘ φ) atTop (𝓝 0) →
      Tendsto (w ∘ φ) atTop (𝓝 1)) :
    limsup w atTop<1 ↔ 0<liminf r atTop := by
  constructor
  · intro h
    by_contra! hno
    have hr : liminf r atTop=0 := le_antisymm hno
      (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop hr₁) hr₀)
    obtain ⟨φ,hφ,hφ'⟩ := exists_seq_tendsto_liminf
      (isCoboundedUnder_ge_of_eventually_le atTop hr₁) (isBoundedUnder_of_eventually_ge hr₀)
    rw [hr] at hφ
    have hon := hvan φ hφ' hφ
    obtain ⟨c,hc,hc'⟩ := exists_between h
    have hev := eventually_lt_of_limsup_lt hc (isBoundedUnder_of_eventually_le hw₁)
    exact hc'.not_ge (le_of_tendsto hon ((hφ'.eventually hev).mono fun _ x => x.le))
  · intro h
    let a := min (liminf r atTop/2) (1/2)
    have ha : 0<a := lt_min (by positivity) (by norm_num)
    have ha' : a≤1 := (min_le_right ..).trans (by norm_num)
    have hh : a < liminf r atTop := (min_le_left ..).trans_lt (by linarith)
    obtain ⟨c,hc,hc'⟩ := hgain a ha ha'
      ((eventually_lt_of_lt_liminf hh (isBoundedUnder_of_eventually_ge hr₀)).mono fun _ x => x.le)
    exact (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hw₀) hc').trans_lt hc

/-- Conversion from a uniform bound on the Gaussian variational value to
a uniform bound relative to the actual quantile. -/
theorem gain_to_quantile {γ : ℝ} (hγ : 0<γ) (hγ' : γ<1) :
    ∃ M>0, ∃ c ∈ Ioo (0:ℝ) 1, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (_hn : T≠0) {L : ℝ}, M≤L →
      ∀ {w : ℝ≥0∞}, w ≤ ENNReal.ofReal √((1-γ)*matrixBound 0 hT L) →
      w.toReal ≤ c * normQuantile 0 T L := by
  let c := √((1-γ)/(1-γ/2))
  have hz : 0<1-γ := by linarith
  have hb : 0<1-γ/2 := by linarith
  have hc : 0<c := sqrt_pos.mpr (div_pos hz hb)
  have hc' : c<1 := by
    apply (sqrt_lt' zero_lt_one).mpr
    rw [one_pow]
    exact (div_lt_one hb).mpr (by linarith)
  obtain ⟨M,hM,H⟩ := uniform_matrix_sandwich (ε := γ/2) (by positivity) (by linarith)
  refine ⟨M,hM,c,⟨hc,hc'⟩,?_⟩
  intro i _ _ T hT hn L hL w hw
  have hL' := hM.trans_le hL
  let q := normQuantile 0 T L
  have hq : 0≤q := center_norm_nonneg hT hL'
  have hl := (H (0:E i) hT hn hL).1
  have he : squareQuantile 0 T L = q^2 := by
    rw [show q=√(squareQuantile 0 T L) from normQuantile_eq_sqrt _ hT hn hL',
      sq_sqrt (squareQuantile_nonneg _ hT hn hL')]
  rw [he] at hl
  have hh := mul_le_mul_of_nonneg_left hl (div_pos hz hb).le
  rw [← mul_assoc,div_mul_cancel₀ _ hb.ne'] at hh
  have hwr := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw) ENNReal.ofReal_ne_top).mpr hw
  rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hwr
  apply hwr.trans
  apply (sqrt_le_iff).mpr
  refine ⟨mul_nonneg hc.le hq,?_⟩
  simpa only [c,mul_pow,sq_sqrt (div_pos hz hb).le] using hh

end
end ConfidenceBalls.TraceCriterion
