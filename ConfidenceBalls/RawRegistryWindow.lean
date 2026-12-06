module

public import ConfidenceBalls.ContactWindowPositive
public import ConfidenceBalls.ContactWindowLimit
public import ConfidenceBalls.ContactWindowShift
public import ConfidenceBalls.RawRegistryWeakRates
public import ConfidenceBalls.WorkedDesign

/-! The Gaussian reference at a fixed extra confidence exponent.
The physical bias is held fixed when changing the exponent, so the
logarithmic window position changes by a bounded amount. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def windowGoal (d : ℕ → ℕ) (L : ℕ → ℝ) (τ : ℝ) : RegistryTarget := fun Γ b i j W =>
  let G := diffCov Γ
  let B := threshold Γ τ i j
  let z := fun t => windowPosition (d t) (L t) (MultiFace.diag G) i j (b t)
  Tendsto b atTop (𝓝 B) ∧
    ((Tendsto z atTop atBot ∧ W = oneProgram G τ B i) ∨
     (Tendsto z atTop atTop ∧ W = closedCurve G τ B i j))

/-- All designs have the ordinary and bounded-contact conclusions.
The manuscript also specifies the two moving limits at its worked design. -/
def strongGoal (d : ℕ → ℕ) (L : ℕ → ℝ) (τ : ℝ) : RegistryTarget := fun Γ b i j W =>
  iidTarget True Γ d L b τ i j W ∨
    (Γ = Worked.study ∧ τ = 1 ∧ windowGoal d L τ Γ b i j W)

theorem strong_gaussian_limit (d : ℕ → ℕ) (N L b : ℕ → ℝ) {τ W : ℝ}
    (hτ : 0 < τ) (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ)/L n) atTop (𝓝 τ)) (hN : ∀ n, 0 < N n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i ≠ j) (hn : ∀ n, 0 ≤ b n)
    (h : strongGoal d L τ Γ b i j W) :
    Tendsto (fun n => rawSquared (d n) (N n) (L n) Γ i j (b n)) atTop (𝓝 W) := by
  rcases h with h | ⟨_, rfl, hb, ⟨hz, rfl⟩ | ⟨hz, rfl⟩⟩
  · exact registry_squared_limit d N L b hτ hL hd hN hΓ i j hij hn (iid_target_regime h)
  · exact minus_original_limit d N L b zero_lt_one hL hd hN hΓ i j hij hn hb hz
  · exact plus_original_limit d N L b hL hd hN hΓ i j hij hn hb hz

theorem shifted_ratio {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (a : ℝ) :
    Tendsto (fun t => (L t+a)/L t) atTop (𝓝 1) := by
  have h : Tendsto (fun t => a/L t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
  apply (show Tendsto (fun t => 1+a/L t) atTop (𝓝 1) by
    simpa only [add_zero] using h.const_add 1).congr'
  filter_upwards [hL.eventually_gt_atTop 0] with t ht
  rw [add_div, div_self ht.ne']

theorem shifted_window_ball (d : ℕ → ℕ) (N L : ℕ → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hL : Tendsto L atTop atTop) (hd : Tendsto (fun t => (d t : ℝ)/L t) atTop (𝓝 τ))
    (hN : ∀ t, 0 < N t) {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i ≠ j) (a : ℝ) :
    ∃ K : (t : ℕ) → Experiment.Rule (Data (Fin (d t)) (Fin 2)) (V (d t)),
      (∀ t, IsMarkovKernel (K t)) ∧
      (∀ t, Experiment.valid (original ((N t)⁻¹ • Γ)) Prod.fst (K t) (coverage (twoFaces i j))
        ⊤ (SingleLower.ee (-(L t+a)))) ∧
      ∀ u : Bool, let k := LabelSelection.selected u i j; let f := LabelSelection.selected (!u) i j
        ∀ (b : ℕ → ℝ), (∀ t, 0 ≤ b t) → ∀ W, windowGoal d L τ Γ b k f W → ∀ ε > 0,
          ∀ᶠ t in atTop, Experiment.valid (original ((N t)⁻¹ • Γ)) Prod.fst (K t)
            (rawShell (d t) (N t) (L t) k (b t)) (ENNReal.ofReal (√(L t*(W+ε)/N t)))
            (SingleLower.ee (-(L t+a))) := by
  let J t := L t+a
  have hr := shifted_ratio hL a
  obtain ⟨hJ, hi⟩ := level_limits (l:=J) hL hr
  have hd' : Tendsto (fun t => (d t : ℝ)/J t) atTop (𝓝 τ) := by
    apply (show Tendsto (fun t => ((d t : ℝ)/L t)*(L t/J t)) atTop (𝓝 τ) by
      simpa only [mul_one] using hd.mul hi).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with t h
    field_simp [h.ne']
  obtain ⟨K, hK, hcov, hw⟩ := raw_common_ball_sharp d N J hτ hJ hd' hN hΓ i j hij
  refine ⟨K, hK, hcov, ?_⟩
  intro u
  dsimp only
  intro b hn W htarget ε hε
  let k := LabelSelection.selected u i j
  let f := LabelSelection.selected (!u) i j
  let D := MultiFace.diag (diffCov Γ)
  have hD : D.PosDef := (congruence_posDef hΓ (delta_injective (ι:=Fin 2))).submatrix (Option.some_injective _)
  let b' t := max (L t/J t) 0 * b t
  have hn' t : 0 ≤ b' t := mul_nonneg (le_max_right ..) (hn t)
  have hscale : Tendsto (fun t => max (L t/J t) 0) atTop (𝓝 1) := by
    simpa only [max_eq_left one_pos.le] using hi.max (tendsto_const_nhds (x:=(0:ℝ)))
  obtain ⟨hb, hcase⟩ := htarget
  have hb' : Tendsto b' atTop (𝓝 (threshold Γ τ k f)) := by
    simpa only [b', one_mul] using hscale.mul hb
  have reg : movingTarget (diffCov Γ) d J b' τ k f W := by
    rcases hcase with ⟨hz, hW⟩ | ⟨_, hW⟩
    · refine Or.inr ⟨hb', ?_, hW⟩
      have hlog : Tendsto (fun t => log (J t/L t)) atTop (𝓝 0) := by
        simpa only [log_one, Function.comp_def, J] using (continuousAt_log one_ne_zero).tendsto.comp hr
      have dim := SingleLower.dimension_tendsto d L hτ hL hd
      apply tendsto_atBot.mpr
      intro x
      filter_upwards [hz.eventually_le_atBot (x-a-1), hlog.eventually (lt_mem_nhds (by norm_num : (-2:ℝ)<0)),
        dim.eventually_gt_atTop 0, hL.eventually_gt_atTop 0, hJ.eventually_gt_atTop 0] with t ht hlog' hdim hl hj
      dsimp only [b']
      rw [max_eq_left (div_nonneg hl.le hj.le), window_shift (d t) hdim hl hj (hn t) hD k f]
      change windowPosition (d t) (L t) D k f (b t) ≤ x-a-1 at ht
      have eq : J t-L t = a := by dsimp [J]; ring
      linarith only [eq, ht, hlog']
    · exact Or.inl (Or.inl ⟨_, hb', hW⟩)
  have hc : Tendsto (fun t => J t/L t*(W+ε/2)) atTop (𝓝 (W+ε/2)) := by
    simpa only [one_mul] using hr.mul_const (W+ε/2)
  filter_upwards [(hw u).1 b' hn' W reg (ε/2) (half_pos hε), hL.eventually_gt_atTop 0,
    hJ.eventually_gt_atTop 0, hc.eventually (gt_mem_nhds (show W+ε/2<W+ε by linarith))] with t ht hl hj hsmall
  have heq : b' t = L t/J t*b t := by simp only [b', max_eq_left (div_nonneg hl.le hj.le)]
  rw [scaled_shell (d t) (hN t) hl hj, ← heq]
  apply Experiment.valid_mono ht subset_rfl
  apply ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (div_le_div_of_nonneg_right _ (hN t).le))
  have bound := mul_le_mul_of_nonneg_left hsmall.le hl.le
  rwa [show L t*(J t/L t*(W+ε/2)) = J t*(W+ε/2) by field_simp] at bound

end
end ConfidenceBalls.Raw.Registry
