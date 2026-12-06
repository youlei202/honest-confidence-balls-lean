module

public import ConfidenceBalls.GaussianRegistryTheorem

/-! The exact minimax lower and upper limits on the identified side of
the sharp moving testing window for the physical three-study experiment.
The observable selection rule does not require the nominal bias. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

theorem minus_label_limit (d : ℕ→ℕ) (L b : ℕ→ℝ) {τ B : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2) (hij : i≠j) (hn : ∀n,0≤b n) (hb : Tendsto b atTop (𝓝 B))
    (hB : B=squaredContact τ (MultiFace.diag G) i j)
    (hz : Tendsto (fun n=>windowPosition (d n) (L n) (MultiFace.diag G) i j (b n)) atTop atBot) :
    Tendsto (fun n=>labelSquared (d n) (L n) G (twoFaces i j) i (b n)) atTop (𝓝 (oneProgram G τ B i)) := by
  let W:=oneProgram G τ B i
  obtain ⟨k,hk,hc,hw⟩:=common_registry_ball_sharp d L hτ hL hv hG i j hij
  let R n:=labelRadius (d n) (L n) G (twoFaces i j) (freeFace i) (spike (b n) (registry i))
  have upper (ε : ℝ) (hε : 0<ε) : ∀ᶠ n in atTop,R n≤ENNReal.ofReal (√(L n*(W+ε))) :=
    (hw false b hn W (Or.inr (Or.inl ⟨Or.inr ⟨hB ▸ hb,hz⟩,congrArg (fun x=>oneProgram G τ x i) hB⟩)) ε hε).mono
      fun n hu=>sInf_le ⟨k n,hk n,hc n,hu⟩
  have oracle : Tendsto (fun n=>labelSquared (d n) (L n) G {freeFace i} i (b n)) atTop (𝓝 W):=
    limit_known_label d L b hτ hL hv hG i hn hb
  have hW : 0≤W:=le_of_tendsto_of_tendsto tendsto_const_nhds oracle ((hL.eventually_gt_atTop 0).mono (fun n h=>div_nonneg (sq_nonneg _) h.le))
  apply tendsto_order.mpr
  constructor
  · intro c hc'
    filter_upwards [hL.eventually_gt_atTop 0,upper 1 zero_lt_one,oracle.eventually (lt_mem_nhds hc')] with n hl hu ho
    have hr:=ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu) (oracle_radius_le (d n) (L n) G i j (b n))
    exact ho.trans_le (div_le_div_of_nonneg_right ((sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mpr hr) hl.le)
  · intro c hc'
    let ε:=(c-W)/2
    have hε : 0<ε:=by dsimp only [ε];linarith
    filter_upwards [hL.eventually_gt_atTop 0,upper ε hε] with n hl hu
    have hr:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
    rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hr
    have hsq:=(sq_le_sq₀ ENNReal.toReal_nonneg (sqrt_nonneg _)).mpr hr
    rw [sq_sqrt (mul_nonneg hl.le (add_nonneg hW hε.le))] at hsq
    have hle : (R n).toReal^2/L n≤W+ε:=(div_le_iff₀ hl).mpr (by simpa only [mul_comm (W+ε)] using hsq)
    exact hle.trans_lt (by dsimp only [ε];linarith)

theorem minus_original_limit (d : ℕ→ℕ) (N L b : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j) (hn : ∀n,0≤b n)
    (hb : Tendsto b atTop (𝓝 (threshold Γ τ i j)))
    (hz : Tendsto (fun n=>windowPosition (d n) (L n) (MultiFace.diag (diffCov Γ)) i j (b n)) atTop atBot) :
    Tendsto (fun n=>rawSquared (d n) (N n) (L n) Γ i j (b n)) atTop
      (𝓝 (oneProgram (diffCov Γ) τ (threshold Γ τ i j) i)) := by
  simp only [raw_squared _ (hN _) _ hΓ]
  exact minus_label_limit d L b hτ hL hv (congruence_posDef hΓ (delta_injective (ι:=Fin 2))) i j hij hn hb rfl hz

end
end ConfidenceBalls.Contact
