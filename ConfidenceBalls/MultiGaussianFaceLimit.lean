module

public import ConfidenceBalls.MultiGaussianFaceSharp

/-! Simultaneous statistical attainment of the union-fiber upper bound
on every nominal face at critical dimension. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every mean is unrestricted apart from the stated reliable labels.
The sequence of rules is chosen before the nominal face or the requested
asymptotic tolerance. Each radius and each center uses the data alone. -/
theorem paper_faces_upper {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι))
    (h₀ : ℕ) (hk : Fintype.card (Option ι)≤h₀) (m : ℕ→ℕ) (L : ℕ→ℝ) {τ cut : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(m n:ℝ)/L n) atTop (𝓝 τ))
    (hs : ∀j,safeCut τ (G (some j) (some j)) cut) :
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (h₀+m n)) ι) (E (Fin (h₀+m n))),
      (∀n,IsMarkovKernel (k n)) ∧ ∀ ε>0, ∀ᶠ n in atTop,
        Experiment.valid (model G) Prod.fst (k n) (coverage F) ⊤ (ENNReal.ofReal (exp (-L n))) ∧
        ∀ J : Finset ι, (∃ A∈F,A⊆J) → Experiment.valid (model G) Prod.fst (k n) (nominal J)
          (ENNReal.ofReal (√(L n*(sharp G F J τ cut+ε)))) (ENNReal.ofReal (exp (-L n))) := by
  classical
  obtain ⟨cap,hcap⟩:=exists_safeCut τ (hG.diag_pos (i := none))
  obtain ⟨Q,hQ,hQpos,hcal⟩:=pivot_unit (Fin h₀×Option ι) hG m L hτ hL hv
  let v (n : ℕ):=(m n:ℝ)/L n
  let p (n : ℕ):=shrink τ (v n) (Q n)
  have hp : Tendsto p atTop (𝓝 1) := tendsto_shrink hτ hv hQ
  let a (n : ℕ):=1/((n:ℝ)+1)
  have ha (n : ℕ) : 0<a n := by dsimp [a];positivity
  have ha0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let δ (n : ℕ):=ENNReal.ofReal (exp (-L n))
  let Rule (n : ℕ):=Experiment.Rule (Data (Fin (h₀+m n)) ι) (E (Fin (h₀+m n)))
  let ok (n : ℕ) (K : Rule n) := IsMarkovKernel K ∧ Experiment.valid (model G) Prod.fst K (coverage F) ⊤ (δ n) ∧
    ∀ J : Finset ι, (∃ A∈F,A⊆J) → Experiment.valid (model G) Prod.fst K (nominal J)
      (ENNReal.ofReal (√(L n*(sharp G F J τ cut+a n)/p n))) (δ n)
  have hex : ∀ᶠ n in atTop, ∃ K : Rule n,ok n K := by
    filter_upwards [hcal,hL.eventually_gt_atTop 0,hv.eventually (lt_mem_nhds hτ)] with n hc hLn hvn
    obtain ⟨K,hK,hh,hw⟩:=finite_upper hG F h₀ (m n) hk (Fintype.card_fin _) hτ hLn hvn
      (zero_lt_one.trans (hQpos n)) (ha n) hs hcap
    have hδ : (splitLaw (Fin (m n)) (Fin h₀×Option ι) G)
        (pivotOverflow (Fin (m n)) (Fin h₀×Option ι) G (L n) (Q n))≤δ n := by
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hc
    refine ⟨K,hK,fun s hs'=>(hh s hs').trans hδ,?_⟩
    intro J he s hs'
    have hw':=(hw J he s hs').trans hδ
    rwa [frontier_eq_sharp hG F J hτ hcap] at hw'
  let k (n : ℕ) : Rule n:=if h : ∃ K : Rule n,ok n K then h.choose else Kernel.deterministic (fun _=>(0,⊤)) measurable_const
  have hmk (n : ℕ) : IsMarkovKernel (k n) := by
    dsimp only [k]
    split_ifs with h
    · exact h.choose_spec.1
    · infer_instance
  refine ⟨k,hmk,?_⟩
  intro ε hε
  have happ (J : Finset ι) : ∀ᶠ n in atTop, (sharp G F J τ cut+a n)/p n≤sharp G F J τ cut+ε := by
    have h : Tendsto (fun n=>(sharp G F J τ cut+a n)/p n) atTop (𝓝 (sharp G F J τ cut)) := by
      have hh:=((tendsto_const_nhds (x := sharp G F J τ cut)).add ha0).div hp one_ne_zero
      rw [add_zero,div_one] at hh
      exact hh.congr (fun _=>rfl)
    exact h.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [hex,hL.eventually_gt_atTop 0,eventually_all.mpr happ] with n hn hLn hbound
  have ho : ok n (k n) := by dsimp [k];rw [dite_eq_left hn];exact hn.choose_spec
  refine ⟨ho.2.1,?_⟩
  intro J hJ
  apply Experiment.valid_mono (ho.2.2 J hJ) Subset.rfl
  apply ENNReal.ofReal_le_ofReal
  apply sqrt_le_sqrt
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hbound J) hLn.le

end
end ConfidenceBalls.MultiFace
