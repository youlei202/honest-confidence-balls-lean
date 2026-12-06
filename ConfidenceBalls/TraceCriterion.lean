module

public import ConfidenceBalls.TraceUniformGain
public import ConfidenceBalls.TraceNecessity

/-! The covariance trace criterion for an arbitrary sequence of Gaussian
target and diagnostic experiments. The minimax radius permits arbitrary
randomized confidence balls. -/

@[expose] public section

namespace ConfidenceBalls.TraceCriterion

open MeasureTheory ProbabilityTheory Filter Real Matrix Set TraceExperiment TraceGaussian TraceQuantile
open scoped ENNReal Topology

noncomputable section

/-- A fixed proportional gain over the trusted Gaussian quantile is
equivalent to a strictly positive lower limiting removable trace fraction.
A vanishing fraction forces the minimax radius ratio to approach one.
The target and diagnostic dimensions and their coordinate systems can
change independently from index to index. -/
theorem paper_trace (I J : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
    (C : (n : ℕ) → Matrix (I n) (I n) ℝ) (K : (n : ℕ) → Matrix (I n) (J n) ℝ)
    (hC : ∀ n, (C n).PosSemidef) (hn : ∀ n, C n+K n*(K n)ᵀ≠0)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) :
    let S n := K n*(K n)ᵀ
    let T n := C n+S n
    let r n := (S n).trace/scale (T n) (L n)
    let w n := (width (C n) (K n) (L n)).toReal/normQuantile 0 (T n) (L n)
    (limsup w atTop<1 ↔ 0<liminf r atTop) ∧
      (Tendsto r atTop (𝓝 0) → Tendsto w atTop (𝓝 1)) := by
  let S n := K n*(K n)ᵀ
  let T n := C n+S n
  let r n := (S n).trace/scale (T n) (L n)
  let w n := (width (C n) (K n) (L n)).toReal/normQuantile 0 (T n) (L n)
  have hS n : (S n).PosSemidef := by simpa [S] using Matrix.posSemidef_self_mul_conjTranspose (K n)
  have hT n : (T n).PosSemidef := (hC n).add (hS n)
  have hr : ∀ᶠ n in atTop, 0≤r n ∧ r n≤1 := (hL.eventually_gt_atTop 0).mono
    fun n h => trace_fraction_range (hC n) (K n) (hn n) h
  have hw : ∀ᶠ n in atTop, 0≤w n ∧ w n≤1 := by
    filter_upwards [hL.eventually_gt_atTop 0] with n hl
    exact ⟨div_nonneg ENNReal.toReal_nonneg (center_norm_nonneg (hT n) hl),
      trusted_ratio_le (hC n) (K n) hl⟩
  have hsub (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (hv : Tendsto (r ∘ φ) atTop (𝓝 0)) :
      Tendsto (w ∘ φ) atTop (𝓝 1) :=
    @no_gain_of_vanishing (fun n => I (φ n)) (fun n => J (φ n))
      (fun n => inferInstanceAs (Fintype (I (φ n)))) (fun n => inferInstanceAs (DecidableEq (I (φ n))))
      (fun n => inferInstanceAs (Fintype (J (φ n)))) (fun n => inferInstanceAs (DecidableEq (J (φ n))))
      (fun n => C (φ n)) (fun n => K (φ n))
      (fun n => hC (φ n)) (fun n => hn (φ n)) (L ∘ φ) (hL.comp hφ) hv
  refine ⟨fraction_iff r w (hr.mono fun _ h => h.1) (hr.mono fun _ h => h.2)
    (hw.mono fun _ h => h.1) (hw.mono fun _ h => h.2) ?_ hsub,
    no_gain_of_vanishing I J C K hC hn L hL⟩
  intro α hα _ het
  obtain ⟨c,hc,M,_,H⟩ := uniform_gain hα
  refine ⟨c,hc.2,?_⟩
  filter_upwards [hL.eventually_ge_atTop M,het] with n hLn hαn
  exact H (hC n) (K n) (hn n) hLn hαn

end
end ConfidenceBalls.TraceCriterion
