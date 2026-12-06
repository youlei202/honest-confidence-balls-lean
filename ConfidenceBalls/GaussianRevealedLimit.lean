module

public import ConfidenceBalls.GaussianRevealedEquivalence
public import ConfidenceBalls.GaussianLabelLimit

/-! The limiting width on a revealed face agrees with the one-face
variational program at every finite length. One honest ball attains these
limits and the trusted-pair limit along arbitrarily large free biases. -/

@[expose] public section

namespace ConfidenceBalls.Revealed

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection MultiFace GaussianMeanReduction Contact
open scoped ENNReal Topology

noncomputable section

def scalarProfile (G : Full (Fin 2)) (τ : ℝ) (i : Fin 2) (b : ℝ) :=
  configurationValue (reduced G i) τ (oneGram (b/(freeScale G i)^2))

def pairBound (G : Full (Fin 2)) (τ : ℝ) (i : Fin 2) :=
  Radial.upperRadius τ 0 1*residualCov G i none none

theorem scalar_cap {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) {τ : ℝ} (hτ : 0<τ) (b : ℝ) :
    scalarProfile G τ i b≤pairBound G τ i := by
  have hh:=configuration_le_cap (reduced_positive hG i) hτ (oneGram (b/(freeScale G i)^2))
  rwa [configurationBound,trusted_variance hG] at hh

theorem scalar_revealed_limit {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) {τ : ℝ} (hτ : 0<τ)
    (b : ℕ→ℝ) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n=>scalarProfile G τ i (b n)) atTop (𝓝 (pairBound G τ i)) := by
  let t:=(freeScale G i)^2
  have ht : 0<t:=sq_pos_of_pos (freeScale_pos hG i)
  have he : Tendsto (fun n=>b n/t) atTop atTop:=tendsto_atTop.mpr fun r=>
    (hb.eventually_ge_atTop (r*t)).mono (fun n h=>(le_div_iff₀ ht).mpr h)
  have hh:=(scalar_profile_at_infinity (reduced_positive hG i) (whitened hG i) hτ).comp he
  rwa [configurationBound,trusted_variance hG] at hh

theorem known_profile_error (d : ℕ→ℕ) (L b : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) (hb : ∀n,0≤b n) :
    Tendsto (fun n=>labelSquared (d n) (L n) G {freeFace i} i (b n)-scalarProfile G τ i (b n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr;intro ε hε
  filter_upwards [uniform_configuration_profile d L hτ hL hv (reduced_positive hG i) (whitened hG i) (half_pos hε)] with n hn
  have hp : (oneGram (b n/(freeScale G i)^2)).PosSemidef:=Matrix.PosSemidef.diagonal (fun _=>div_nonneg (hb n) (sq_nonneg _))
  have hh:=(hn _ hp).trans_lt (half_lt_self hε)
  simpa only [Real.dist_eq,sub_zero,labelSquared,known_radius _ hG i,scalarProfile] using hh

theorem known_escape (d : ℕ→ℕ) (L b : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2)
    (hn : ∀n,0≤b n) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n=>labelSquared (d n) (L n) G {freeFace i} i (b n)) atTop (𝓝 (pairBound G τ i)) := by
  have hh:=(known_profile_error d L b hτ hL hv hG i hn).add (scalar_revealed_limit hG i hτ b hb)
  simpa only [sub_add_cancel,zero_add] using hh

theorem finite_value (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i : Fin 2) {b : ℝ} (hb : 0≤b) : scalarProfile G τ i b=oneProgram G τ b i := by
  have hh:=(known_profile_error d L (fun _=>b) hτ hL hv hG i (fun _=>hb)).add (tendsto_const_nhds (x:=scalarProfile G τ i b))
  simp only [sub_add_cancel,zero_add] at hh
  exact tendsto_nhds_unique hh (limit_known_label d L _ hτ hL hv hG i (fun _=>hb) tendsto_const_nhds)

theorem known_rule (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) :
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (E (Fin (d n))), (∀n,IsMarkovKernel (k n)) ∧
      (∀n,Experiment.valid (model G) Prod.fst (k n) (coverage {freeFace i}) ⊤ (SingleLower.ee (-L n))) ∧
      ∀ ε>0, ∀ᶠ n in atTop, ∀b≥0,Experiment.valid (model G) Prod.fst (k n)
        (nominal (freeFace i)∩Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) (spike b (registry i)))
        (ENNReal.ofReal (√(L n*(oneProgram G τ b i+ε)))) (SingleLower.ee (-L n)) := by
  classical
  obtain ⟨K,hK,hs⟩:=uniform_configuration_upper d L hτ hL hv (reduced_positive hG i) (whitened hG i)
  let valid (n : ℕ):=Experiment.valid (model G) Prod.fst (liftedRule G i (K n)) (coverage {freeFace i}) ⊤ (SingleLower.ee (-L n))
  let fallback n : Experiment.Rule (Data (Fin (d n)) (Fin 2)) (E (Fin (d n))):=Kernel.deterministic (fun _=>(0,⊤)) measurable_const
  let k n:=if valid n then liftedRule G i (K n) else fallback n
  have hk n : IsMarkovKernel (k n):=by
    dsimp only [k];split_ifs
    · let _:=hK n;infer_instance
    · exact inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _))
  refine ⟨k,hk,?_,?_⟩
  · intro n;dsimp only [k];split_ifs with h
    · exact h
    · intro s _;change (Kernel.deterministic _ _ ∘ₘ model G s) (Experiment.failure s.1 ⊤)≤_
      rw [Measure.deterministic_comp_eq_map,Measure.map_apply measurable_const (Experiment.measurable_failure _ _)]
      have hem : (fun _ : Data (Fin (d n)) (Fin 2)=>(0,⊤)) ⁻¹' Experiment.failure s.1 ⊤=∅:=by ext x;simp [Experiment.failure]
      rw [hem,measure_empty];exact bot_le
  · intro ε hε
    filter_upwards [hs ε hε] with n hn
    have hc : valid n:=lifted_cover hG i (K n) _ _ hn.1
    intro b hb
    dsimp only [k];rw [ite_eq_left hc,← finite_value d L hτ hL hv hG i hb]
    exact lifted_width hG i (K n) (L n) b _ _ (hn.2 _)

end
end ConfidenceBalls.Revealed
