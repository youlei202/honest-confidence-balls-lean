module

public import ConfidenceBalls.GaussianLabelGraph
public import ConfidenceBalls.GaussianFaceRadius

/-! One measurable rule independent of the true configuration and of the
reliable label achieves the full union-fiber loss along all convergent
bias-Gram sequences in the critical regime. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem common_label_upper (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) :
    let η:=Fin (Fintype.card (Option ι))
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) ι) (E (Fin (d n))), (∀n,IsMarkovKernel (k n)) ∧
      (∀n,Experiment.valid (model G) Prod.fst (k n) (coverage F) ⊤ (SingleLower.ee (-L n))) ∧
      ∀ A∈F, ∀ (Bs : ℕ→Matrix ι ι ℝ) (B : Matrix ι ι ℝ), Tendsto Bs atTop (𝓝 B) → ∀ ε>0, ∀ᶠ n in atTop,
        Experiment.valid (model G) Prod.fst (k n) (nominal A ∩ Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) (Bs n))
          (ENNReal.ofReal (√(L n*(labelValue η G F A τ B+ε)))) (SingleLower.ee (-L n)) := by
  classical
  let b:=Fintype.card (Option ι)
  let m n:=d n-b
  let v (n : ℕ):=(m n:ℝ)/L n
  obtain ⟨eq,hv'⟩:=tail_dimension d L hτ hL hv b
  obtain ⟨Q,hQ,hQpos,hcal⟩:=pivot_unit (Fin b×Option ι) hG m L hτ hL hv'
  let p n:=shrink τ (v n) (Q n)
  have hp : Tendsto p atTop (𝓝 1):=tendsto_shrink hτ hv' hQ
  let e (n : ℕ):=1/((n:ℝ)+1)
  have he (n : ℕ) : 0<e n := by dsimp [e];positivity
  have heL : Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let Rule (n : ℕ):=Experiment.Rule (Data (Fin (d n)) ι) (E (Fin (d n)))
  let ok (n : ℕ) (K : Rule n):=IsMarkovKernel K ∧ Experiment.valid (model G) Prod.fst K (coverage F) ⊤ (SingleLower.ee (-L n)) ∧
    ∀ A∈F, ∀ B : Matrix ι ι ℝ, Experiment.valid (model G) Prod.fst K (nominal A ∩ Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) B)
      (ENNReal.ofReal (√(L n*(labelValue (Fin b) G F A τ (p n•B)+e n)/p n))) (SingleLower.ee (-L n))
  have hex : ∀ᶠ n in atTop,∃K : Rule n,ok n K := by
    filter_upwards [eq,hcal,hL.eventually_gt_atTop 0,hv'.eventually (lt_mem_nhds hτ)] with n en hn hl hpos
    obtain ⟨K,hK,hh,hw⟩:=finite_label_rule (σ:=Fin (d n)) hG F b (m n) le_rfl (by rw [Fintype.card_fin];exact en.symm)
      hτ hl hpos (zero_lt_one.trans (hQpos n)) (he n)
    have hδ : (splitLaw (Fin (m n)) (Fin b×Option ι) G) (pivotOverflow (Fin (m n)) (Fin b×Option ι) G (L n) (Q n))≤
        SingleLower.ee (-L n) := by
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hn
    exact ⟨K,hK,fun s hs=>(hh s hs).trans hδ,fun A ha B s hs=>(hw A ha B s hs).trans hδ⟩
  let fallback (n : ℕ) : Rule n:=Kernel.deterministic (fun _=>(0,⊤)) measurable_const
  let k (n : ℕ) : Rule n:=if h : ∃ K : Rule n,ok n K then h.choose else fallback n
  have hk n : IsMarkovKernel (k n):=by dsimp only [k];split_ifs with h;exact h.choose_spec.1;infer_instance
  have honest n : Experiment.valid (model G) Prod.fst (k n) (coverage F) ⊤ (SingleLower.ee (-L n)) := by
    dsimp only [k];split_ifs with h
    · exact h.choose_spec.2.1
    · intro s _
      change (Kernel.deterministic _ _ ∘ₘ model G s) (Experiment.failure s.1 ⊤)≤_
      rw [Measure.deterministic_comp_eq_map,Measure.map_apply measurable_const (Experiment.measurable_failure _ _)]
      have hem : (fun _ : Data (Fin (d n)) ι=>(0,⊤)) ⁻¹' Experiment.failure s.1 ⊤=∅ := by
        ext x;simp [Experiment.failure]
      rw [hem,measure_empty];exact bot_le
  refine ⟨k,hk,honest,?_⟩
  intro A hA Bs B hBs ε hε
  let C:=labelValue (Fin b) G F A τ B
  have hB : Tendsto (fun n=>p n•Bs n) atTop (𝓝 B):=by simpa only [one_smul] using hp.smul hBs
  have hu:=upper_near_label (η:=Fin b) hG F A hτ _ hB (half_pos hε)
  have hl : Tendsto (fun n=>(C+ε/2+e n)/p n) atTop (𝓝 (C+ε/2)) := by
    have hh:=((tendsto_const_nhds (x:=C+ε/2)).add heL).div hp one_ne_zero
    change Tendsto (fun n=>(C+ε/2+e n)/p n) atTop (𝓝 ((C+ε/2+0)/1)) at hh
    rwa [add_zero,div_one] at hh
  have hε' : C+ε/2<C+ε:=by linarith
  filter_upwards [hex,hu,hl.eventually (gt_mem_nhds hε'),hL.eventually_gt_atTop 0,hp.eventually (lt_mem_nhds zero_lt_one)]
    with n hn hub hlim hLn hpn
  have ho : ok n (k n):=by dsimp only [k];rw [dite_eq_left hn];exact hn.choose_spec
  apply Experiment.valid_mono (ho.2.2 A hA (Bs n)) Subset.rfl
  apply ENNReal.ofReal_le_ofReal (sqrt_le_sqrt ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (add_le_add hub (le_refl (e n))) hpn.le).trans hlim.le) hLn.le

end
end ConfidenceBalls.MultiFace
