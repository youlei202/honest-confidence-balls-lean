module

public import ConfidenceBalls.GaussianLabelBall
public import ConfidenceBalls.GaussianLabelLeft

/-! The oracle subexperiment gives the minimax converse both in the
bounded tangency layer and at infinite bias. The same unknown-label rule
attains these lower bounds. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

theorem oracle_radius_le (d : ℕ) (L : ℝ) (G : Full (Fin 2)) (i j : Fin 2) (b : ℝ) :
    labelRadius d L G {freeFace i} (freeFace i) (spike b (registry i))≤
      labelRadius d L G (twoFaces i j) (freeFace i) (spike b (registry i)) := by
  apply sInf_le_sInf
  rintro r ⟨k,hk,hc,hw⟩
  refine ⟨k,hk,Experiment.valid_mono hc ?_ le_rfl,hw⟩
  rintro t ⟨A,hA,hM⟩
  rw [Finset.mem_singleton.mp hA] at hM
  exact ⟨freeFace i,Finset.mem_insert_self ..,hM⟩

theorem contact_or_escape (d : ℕ→ℕ) (L b : ℕ→ℝ) {τ W : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2) (hij : i≠j) (hn : ∀n,0≤b n)
    (h : (contactLayer d L b τ (squaredContact τ (MultiFace.diag G) i j) ∧ W=oneProgram G τ (squaredContact τ (MultiFace.diag G) i j) i) ∨
      (Tendsto b atTop atTop ∧ W=Revealed.pairBound G τ i)) :
    Tendsto (fun n=>labelSquared (d n) (L n) G (twoFaces i j) i (b n)) atTop (𝓝 W) := by
  obtain ⟨k,hk,hc,hw⟩:=common_registry_ball d L hτ hL hv hG i j hij
  let R n:=labelRadius (d n) (L n) G (twoFaces i j) (freeFace i) (spike (b n) (registry i))
  have upper (ε : ℝ) (hε : 0<ε) : ∀ᶠ n in atTop,R n≤ENNReal.ofReal (√(L n*(W+ε))) :=
    (hw false b hn W (Or.inr h) ε hε).mono fun n hu=>sInf_le ⟨k n,hk n,hc n,hu⟩
  have oracle : Tendsto (fun n=>labelSquared (d n) (L n) G {freeFace i} i (b n)) atTop (𝓝 W):=by
    rcases h with ⟨hl,rfl⟩|⟨he,rfl⟩
    · exact limit_known_label d L b hτ hL hv hG i hn (layer_tendsto hL hl)
    · exact Revealed.known_escape d L b hτ hL hv hG i hn he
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

end
end ConfidenceBalls.Contact
