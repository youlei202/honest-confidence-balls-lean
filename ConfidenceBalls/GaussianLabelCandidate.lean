module

public import ConfidenceBalls.GaussianLabelBudget
public import ConfidenceBalls.GaussianRevealedLimit

/-! Known-label reports can be allocated a fixed fraction of the failure
probability while keeping the precise finite-bias curve and the bound of
the reliable pair at arbitrarily large lengths. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

theorem scalar_finite (d : ℕ→ℕ) (L b : ℕ→ℝ) {τ B : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i : Fin 2) (hn : ∀n,0≤b n) (hb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n=>Revealed.scalarProfile G τ i (b n)) atTop (𝓝 (oneProgram G τ B i)) := by
  have hh:=(limit_known_label d L b hτ hL hv hG i hn hb).sub (Revealed.known_profile_error d L b hτ hL hv hG i hn)
  simpa only [sub_sub_cancel,sub_zero] using hh

theorem candidate_ball (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) :
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (E (Fin (d n))), (∀n,IsMarkovKernel (k n)) ∧
      (∀n,Experiment.valid (model G) Prod.fst (k n) (nominal (freeFace i)) ⊤ (partBudget (L n))) ∧
      ∀ (b : ℕ→ℝ), (∀n,0≤b n) → ∀W : ℝ, ((∃ B : ℝ,Tendsto b atTop (𝓝 B) ∧ W=oneProgram G τ B i) ∨ W=Revealed.pairBound G τ i) →
        ∀ε>0, ∀ᶠ n in atTop, Experiment.valid (model G) Prod.fst (k n)
          (nominal (freeFace i)∩Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) (spike (b n) (registry i)))
          (ENNReal.ofReal (√(L n*(W+ε)))) (partBudget (L n)) := by
  obtain ⟨hJ,hup,hdown⟩:=adjusted_limits L hL
  let J n:=adjusted (L n)
  obtain ⟨k,hk,hcov,hwidth⟩:=Revealed.known_rule d J hτ hJ (adjusted_dimension d L hL hv) hG i
  refine ⟨k,hk,?_,?_⟩
  · intro n t ht
    rw [← adjusted_budget]
    exact hcov n t ⟨freeFace i,Finset.mem_singleton_self _,ht⟩
  · intro b hb W hW ε hε
    let x n:=max (L n/J n) 0*b n
    have hx n : 0≤x n:=mul_nonneg (le_max_right ..) (hb n)
    have hV : ∀ᶠ n in atTop,Revealed.scalarProfile G τ i (x n)≤W+ε/4 := by
      rcases hW with ⟨B,hb',rfl⟩|rfl
      · have hv' : Tendsto x atTop (𝓝 B):=by
          simpa only [max_eq_left one_pos.le,one_mul] using (hdown.max (tendsto_const_nhds (x:=(0:ℝ)))).mul hb'
        exact ((scalar_finite d L x hτ hL hv hG i hx hv').eventually (gt_mem_nhds (show oneProgram G τ B i<oneProgram G τ B i+ε/4 by linarith))).mono (fun _ h=>h.le)
      · exact Eventually.of_forall fun n=>(Revealed.scalar_cap hG i hτ _).trans (by linarith)
    have hc : Tendsto (fun n=>J n/L n*(W+ε/2)) atTop (𝓝 (W+ε/2)):=by simpa only [one_mul] using hup.mul_const (W+ε/2)
    filter_upwards [hwidth (ε/4) (by linarith),hV,hL.eventually_gt_atTop 0,hJ.eventually_gt_atTop 0,
      hc.eventually (gt_mem_nhds (show W+ε/2<W+ε by linarith))] with n hn hval hl hj hgap
    rw [← adjusted_budget]
    apply Experiment.valid_mono (hn (x n) (hx n))
    · rintro ⟨θ,M⟩ ⟨hM,hs⟩
      refine ⟨hM,?_⟩
      have hh:=(gram_units hl hj M).trans (congrArg ((L n/J n)•·) (show scaledGram (L n) M=spike (b n) (registry i) from hs))
      change scaledGram (J n) M=spike (x n) (registry i)
      rw [hh]
      simp only [x,spike,smul_smul]
      rw [max_eq_left (show 0≤L n/J n from div_nonneg hl.le hj.le)]
    · apply ENNReal.ofReal_le_ofReal (sqrt_le_sqrt ?_)
      rw [← Revealed.finite_value d L hτ hL hv hG i (hx n)]
      have h' := mul_le_mul_of_nonneg_left hgap.le hl.le
      have he : L n*(J n/L n*(W+ε/2))=J n*(W+ε/2):=by field_simp
      rw [he] at h'
      exact (mul_le_mul_of_nonneg_left (show Revealed.scalarProfile G τ i (x n)+ε/4≤W+ε/2 by linarith) hj.le).trans h'

end
end ConfidenceBalls.Contact
