module

public import ConfidenceBalls.SingleLowerAlternative
public import ConfidenceBalls.SingleUpperGaussian
public import ConfidenceBalls.SingleStability
public import ConfidenceBalls.SingleNominal

/-! A common tilted diagnostic compares width on an exact bias sphere to
unrestricted coverage. The reduction and conditional reflection apply to
every randomized confidence ball, including an infinite-radius report. -/

@[expose] public section

namespace ConfidenceBalls.SingleLower

open Set Metric MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal NNReal Topology

noncomputable section

private theorem study_law {d : ℕ} (p : Vec d × Vec d) :
    (noisePair p.2).map (observed p.1) = SingleUpper.law p.1 p.2 := by
  have he (m : Vec d) : shiftNormal m = SingleUpper.normal m := by
    simpa [shiftNormal,SingleUpper.normal_zero] using (SingleUpper.normal_translate m (0 : Vec d)).map_eq
  rw [observation_law,he,he,SingleUpper.law]

private theorem budget (x : ℝ) : 2*ee x + ee x = 3*ee x := by ring

/-- Below a strict Gram witness, transfer of sphere-width tests to the
common diagnostic rules out every feasible cap. This lemma isolates
the nominal comparison used by the unconditional converse. -/
theorem impossible_of_nominal_transfer (k : ℕ → ℕ) (L Bn : ℕ → ℝ)
    {τ w : ℝ} (hτ : 0 < τ) (hw : 0 ≤ w)
    (hL : Tendsto L atTop atTop) (hk : Tendsto (fun n => (k n : ℝ)/L n) atTop (𝓝 τ))
    {S : OneSource.Gram} (hS : OneSource.PD S) (hc : OneSource.cost τ S < 1)
    (hg : w < OneSource.value S)
    (hnom : ∀ f : (n : ℕ) → Vec (k n) → ℝ≥0∞, (∀ n, Measurable (f n)) → (∀ n x, f n x ≤ 1) →
      (∀ᶠ n in atTop, ∀ b : Vec (k n), ‖b‖^2/L n = Bn n →
        (∫⁻ x, f n x ∂GaussianIsotropic.affine b √2) ≤ ENNReal.ofReal (3*exp (-L n))) →
      Tendsto (fun n => ∫⁻ x, f n x ∂normalScale √(OneSource.diagnostic S/τ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ¬ Experiment.feasible
      (fun p : Vec (k n) × Vec (k n) => SingleUpper.law p.1 p.2) Prod.fst Set.univ
      {p | ‖p.2‖^2/L n = Bn n} (ENNReal.ofReal √(L n*w)) (ee (-L n)) := by
  classical
  let cap (n : ℕ) := ENNReal.ofReal √(L n*w)
  let good (n : ℕ) := Experiment.feasible
    (fun p : Vec (k n) × Vec (k n) => SingleUpper.law p.1 p.2) Prod.fst Set.univ
    {p | ‖p.2‖^2/L n = Bn n} (cap n) (ee (-L n))
  have reduced (n : ℕ) (h : good n) :
      ∃ κ : Experiment.Rule (Vec (k n)) (Vec (k n)), IsMarkovKernel κ ∧
        (∀ b, offsetRisk (noisePair b) κ ⊤ ≤ 3*ee (-L n)) ∧
        (∀ b : Vec (k n), ‖b‖^2/L n = Bn n →
          ∫⁻ x, wide κ (cap n) x ∂GaussianIsotropic.affine b √2 ≤ ENNReal.ofReal (3*exp (-L n))) := by
    have hh : Experiment.feasible (fun s : Vec (k n) × Vec (k n) => (noisePair s.2).map (observed s.1))
        Prod.fst univ (Prod.snd ⁻¹' {b | ‖b‖^2/L n = Bn n}) (cap n) (ee (-L n)) := by
      simp only [study_law]
      exact h
    obtain ⟨κ,hκ,hcov,hwidth⟩ := exists_offset_of_feasible volume (stdGaussian (Vec (k n)))
      noisePair anchor_marginal {b | ‖b‖^2/L n = Bn n} (ee_pos (-L n)) hh
    refine ⟨κ,hκ,fun b => (hcov b).trans_eq (budget _),?_⟩
    intro b hb
    have h' := hwidth b hb
    rw [diagnostic_marginal,affine_diagnostic,budget] at h'
    simpa [ee,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)] using h'
  let K (n : ℕ) (h : good n) := (reduced n h).choose
  let f (n : ℕ) : Vec (k n) → ℝ≥0∞ := if h : good n then wide (K n h) (cap n) else (fun _ => 0)
  have hf (n : ℕ) : Measurable (f n) := by
    by_cases h : good n
    · simpa only [f,dite_eq_left h] using measurable_wide (K n h) (cap n)
    · simpa only [f,dite_eq_right h] using (measurable_const : Measurable (fun _ : Vec (k n) => (0:ℝ≥0∞)))
  have h1 (n : ℕ) (x : Vec (k n)) : f n x ≤ 1 := by
    by_cases h : good n
    · let _ := (reduced n h).choose_spec.1
      simp only [f,dite_eq_left h]
      exact prob_le_one
    · simp [f,h]
  have hsmall : ∀ᶠ n in atTop, ∀ b : Vec (k n), ‖b‖^2/L n = Bn n →
      ∫⁻ x, f n x ∂GaussianIsotropic.affine b √2 ≤ ENNReal.ofReal (3*exp (-L n)) := by
    filter_upwards with n
    intro b hb
    by_cases h : good n
    · simpa only [f,dite_eq_left h] using (reduced n h).choose_spec.2.2 b hb
    · simp [f,h]
  have ht := hnom f hf h1 hsmall
  obtain ⟨e,he,hcase⟩ := alternative_transfer k L hτ hL hk hS hc (C := 3) (by norm_num)
  let tail (n : ℕ) := normalScale (E := Vec (k n)) √(OneSource.value S/τ) {z | ‖z‖^2 ≤ w*L n}
  have htail : Tendsto tail atTop (𝓝 0) := norm_lower_concentration k L hτ (OneSource.value_pos hS) hg hL hk
  have hdouble := ENNReal.Tendsto.const_mul he (a := 2) (Or.inr (by norm_num))
  have hsum : Tendsto (fun n => tail n+((∫⁻ x, f n x ∂normalScale √(OneSource.diagnostic S/τ))+2*e n))
      atTop (𝓝 0) := by simpa using htail.add (ht.add hdouble)
  filter_upwards [hcase,hsum.eventually_lt_const zero_lt_one,hL.eventually_gt_atTop 0] with n he' hlt hLn
  change ¬ good n
  intro h
  let κ := K n h
  let _ : IsMarkovKernel κ := (reduced n h).choose_spec.1
  let qD := normalScale (E := Vec (k n)) √(OneSource.diagnostic S/τ)
  let qG := normalScale (E := Vec (k n)) √(OneSource.value S/τ)
  have hcover := he' κ (reduced n h).choose_spec.2.1
  have hreflect := conditional_reflection qD qG (normalScale_symmetric _) (-OneSource.weight S) κ
    (sqrt_nonneg (L n*w))
  have hm : (1:ℝ≥0∞) ≤ tail n+qG {z | √(L n*w) < ‖z‖} := by
    have hsub : (univ : Set (Vec (k n))) ⊆ {z | ‖z‖^2 ≤ w*L n} ∪ {z | √(L n*w) < ‖z‖} := by
      intro z _
      by_cases hz : √(L n*w) < ‖z‖
      · exact Or.inr hz
      · left
        exact ((pow_le_pow_left₀ (norm_nonneg z) (le_of_not_gt hz) 2).trans_eq
          (sq_sqrt (mul_nonneg hLn.le hw))).trans_eq (mul_comm _ _)
    simpa only [measure_univ] using (measure_mono (μ := qG) hsub).trans (measure_union_le _ _)
  have heq : f n = wide κ (cap n) := by simp [f,h,κ]
  rw [heq] at hlt
  exact hlt.not_ge (hm.trans (add_le_add_right
    (hreflect.trans (add_le_add_right (mul_le_mul_right hcover 2) _)) _))

theorem radius_ge_of_impossible {Θ Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    [MeasurableSpace E] {P : Θ → Measure Ω} {T : Θ → E} {A H : Set Θ} {r δ : ℝ≥0∞}
    (h : ¬Experiment.feasible P T A H r δ) : r ≤ Experiment.radius P T A H δ := by
  apply le_sInf
  rintro r' ⟨κ,hκ,hcov,hwidth⟩
  apply le_of_not_gt
  intro hlt
  exact h ⟨κ,hκ,hcov,Experiment.valid_mono hwidth Subset.rfl hlt.le⟩

/-- The actual minimax radius on any convergent sequence of exact bias
spheres is bounded below by the single-source profile. The infimum is
over all full-data Markov kernels. -/
theorem bounded_lower (k : ℕ → ℕ) (L Bn : ℕ → ℝ) {τ B w : ℝ} (hτ : 0 < τ) (hB : 0 ≤ B)
    (hL : Tendsto L atTop atTop) (hk : Tendsto (fun n => (k n : ℝ)/L n) atTop (𝓝 τ))
    (hBn : Tendsto Bn atTop (𝓝 B)) (hnB : ∀ᶠ n in atTop, 0 ≤ Bn n) (hw : 0 ≤ w)
    (hw' : w < OneSource.profile τ B) :
    ∀ᶠ n in atTop, ENNReal.ofReal √(L n*w) ≤
      Experiment.radius (fun p : Vec (k n) × Vec (k n) => SingleUpper.law p.1 p.2)
        Prod.fst Set.univ {p | ‖p.2‖^2/L n = Bn n} (ENNReal.ofReal (exp (-L n))) := by
  obtain ⟨S,hS,hg,hc,hd⟩ := OneSource.strict_witness hτ hB hw'
  have hn := nominal_small_test k L Bn hτ hB (OneSource.diagnostic_pos hS) hd hL hk hBn hnB
  filter_upwards [impossible_of_nominal_transfer k L Bn hτ hw hL hk hS hc hg hn] with n h
  exact radius_ge_of_impossible h

end
end ConfidenceBalls.SingleLower
