module

public import ConfidenceBalls.ContactWindowLowerRule
public import ConfidenceBalls.GaussianRegistryNestedRaw

/-! On the positive side of the logarithmic window both labels contribute
to the limiting minimax radius. The mixed lower bound uses arbitrary
randomized rules on the original shell. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

private theorem mixed_window_lower (d : ℕ → ℕ) (L b : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ) / L n) atTop (𝓝 1)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2) (hij : i ≠ j) (hn : ∀ n, 0 ≤ b n)
    (hb : Tendsto b atTop (𝓝 (squaredContact 1 (MultiFace.diag G) i j)))
    (hz : Tendsto (fun n => windowPosition (d n) (L n) (MultiFace.diag G) i j (b n)) atTop atTop)
    {c : ℝ} (hc : 0 ≤ c) (hm : c < mixedProgram G 1 (squaredContact 1 (MultiFace.diag G) i j) i j) :
    ∀ᶠ n in atTop, ENNReal.ofReal (√(L n*c)) ≤
      labelRadius (d n) (L n) G (twoFaces i j) (freeFace i) (spike (b n) (registry i)) := by
  apply Filter.Eventually.mono _ (fun n h => SingleLower.radius_ge_of_impossible h)
  by_contra! h
  have dim := SingleLower.dimension_tendsto d L zero_lt_one hL hd
  obtain ⟨φ, hφ, hp⟩ := extraction_of_frequently_atTop
    (h.and_eventually ((dim.eventually_gt_atTop 0).and (hL.eventually_gt_atTop 0)))
  let _ (n : ℕ) : NeZero ((d ∘ φ) n) := ⟨Nat.ne_of_gt (by exact_mod_cast (hp n).2.1)⟩
  exact positive_rule_impossible (d ∘ φ) (L ∘ φ) (b ∘ φ) (fun n => (hp n).2.2)
    (hL.comp hφ.tendsto_atTop) (hd.comp hφ.tendsto_atTop) hG i j hij (fun n => hn (φ n))
    (hb.comp hφ.tendsto_atTop) (hz.comp hφ.tendsto_atTop) hc hm (fun n => (hp n).1)

theorem plus_label_limit (d : ℕ → ℕ) (L b : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ) / L n) atTop (𝓝 1)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2) (hij : i ≠ j) (hn : ∀ n, 0 ≤ b n)
    (hb : Tendsto b atTop (𝓝 (squaredContact 1 (MultiFace.diag G) i j)))
    (hz : Tendsto (fun n => windowPosition (d n) (L n) (MultiFace.diag G) i j (b n)) atTop atTop) :
    Tendsto (fun n => labelSquared (d n) (L n) G (twoFaces i j) i (b n)) atTop
      (𝓝 (closedCurve G 1 (squaredContact 1 (MultiFace.diag G) i j) i j)) := by
  let B := squaredContact 1 (MultiFace.diag G) i j
  let W := closedCurve G 1 B i j
  let R n := labelRadius (d n) (L n) G (twoFaces i j) (freeFace i) (spike (b n) (registry i))
  have hW : 0 ≤ W := closed_nonneg hG zero_lt_one (le_of_tendsto_of_tendsto' tendsto_const_nhds hb hn) i j
  obtain ⟨K, hK, hcov, hwidth⟩ := registry_nested_ball_sharp d L zero_lt_one hL hd hG i j hij
  have upper (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, R n ≤ ENNReal.ofReal (√(L n*(W+ε))) :=
    ((hwidth false).1 b hn W (Or.inl (Or.inl ⟨B, hb, rfl⟩)) ε hε).mono
      fun n hw => sInf_le ⟨K n, hK n, hcov n, hw⟩
  have finite := (upper 1 zero_lt_one).mono (fun n h => ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    rcases lt_max_iff.mp hc with ho | hm
    · have oracle := limit_known_label d L b zero_lt_one hL hd hG i hn hb
      filter_upwards [oracle.eventually (lt_mem_nhds ho), finite, hL.eventually_gt_atTop 0] with n h hf hl
      have hr := ENNReal.toReal_mono hf (oracle_radius_le (d n) (L n) G i j (b n))
      exact h.trans_le (div_le_div_of_nonneg_right ((sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mpr hr) hl.le)
    · by_cases hcneg : c < 0
      · exact (hL.eventually_gt_atTop 0).mono (fun n hl => hcneg.trans_le (div_nonneg (sq_nonneg _) hl.le))
      obtain ⟨a, hca, ham⟩ := exists_between hm
      have ha := (le_of_not_gt hcneg).trans hca.le
      filter_upwards [mixed_window_lower d L b hL hd hG i j hij hn hb hz ha ham,
        finite, hL.eventually_gt_atTop 0] with n h hf hl
      have hr := ENNReal.toReal_mono hf h
      rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hr
      have hsq := (sq_le_sq₀ (sqrt_nonneg _) ENNReal.toReal_nonneg).mpr hr
      rw [sq_sqrt (mul_nonneg hl.le ha)] at hsq
      exact hca.trans_le ((le_div_iff₀ hl).mpr (by simpa only [mul_comm a] using hsq))
  · intro c hc
    change W < c at hc
    let ε := (c-W)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [upper ε hε, hL.eventually_gt_atTop 0] with n h hl
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hr
    have hsq := (sq_le_sq₀ ENNReal.toReal_nonneg (sqrt_nonneg _)).mpr hr
    rw [sq_sqrt (mul_nonneg hl.le (add_nonneg hW hε.le))] at hsq
    have cap : (R n).toReal^2/L n ≤ W+ε := (div_le_iff₀ hl).mpr (by simpa only [mul_comm (W+ε)] using hsq)
    exact cap.trans_lt (by dsimp [ε]; linarith)

theorem plus_original_limit (d : ℕ → ℕ) (N L b : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ)/L n) atTop (𝓝 1)) (hN : ∀ n, 0 < N n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i ≠ j) (hn : ∀ n, 0 ≤ b n)
    (hb : Tendsto b atTop (𝓝 (threshold Γ 1 i j)))
    (hz : Tendsto (fun n => windowPosition (d n) (L n) (MultiFace.diag (diffCov Γ)) i j (b n)) atTop atTop) :
    Tendsto (fun n => rawSquared (d n) (N n) (L n) Γ i j (b n)) atTop
      (𝓝 (closedCurve (diffCov Γ) 1 (threshold Γ 1 i j) i j)) := by
  simp only [raw_squared _ (hN _) _ hΓ]
  exact plus_label_limit d L b hL hd (congruence_posDef hΓ (delta_injective (ι:=Fin 2))) i j hij hn hb hz

end
end ConfidenceBalls.Contact
