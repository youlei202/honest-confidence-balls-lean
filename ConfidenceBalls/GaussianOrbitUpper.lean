module

public import ConfidenceBalls.GaussianOrbitFinite

/-! Uniform statistical upper bound on the entire positive semidefinite
cone. Both the common procedure and the index from which the guarantee
holds are independent of the nominal bias Gram. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem uniform_configuration_upper (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1) :
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) ι) (E (Fin (d n))),
      (∀n,IsMarkovKernel (k n)) ∧ ∀ ε>0, ∀ᶠ n in atTop,
        Experiment.valid (model G) Prod.fst (k n) Set.univ ⊤ (SingleLower.ee (-L n)) ∧
        ∀B : Matrix ι ι ℝ, Experiment.valid (model G) Prod.fst (k n) (Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) B)
          (ENNReal.ofReal (√(L n*(configurationValue G τ B+ε)))) (SingleLower.ee (-L n)) := by
  classical
  let b:=Fintype.card (Option ι)
  let m (n : ℕ):=d n-b
  let v (n : ℕ):=(m n:ℝ)/L n
  obtain ⟨he,hv'⟩:=tail_dimension d L hτ hL hv b
  obtain ⟨Q,hQ,hQpos,hcal⟩:=pivot_unit (Fin b×Option ι) hG m L hτ hL hv'
  let p (n : ℕ):=shrink τ (v n) (Q n)
  have hp : Tendsto p atTop (𝓝 1):=tendsto_shrink hτ hv' hQ
  let e (n : ℕ):=1/((n:ℝ)+1)
  have he0 n : 0<e n:=by dsimp [e];positivity
  have heL : Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let Rule (n : ℕ):=Experiment.Rule (Data (Fin (d n)) ι) (E (Fin (d n)))
  let ok (n : ℕ) (K : Rule n):=IsMarkovKernel K ∧ Experiment.valid (model G) Prod.fst K Set.univ ⊤ (SingleLower.ee (-L n)) ∧
    ∀B : Matrix ι ι ℝ, Experiment.valid (model G) Prod.fst K (Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) B)
      (ENNReal.ofReal (√(L n*(configurationValue G τ B+e n)/p n))) (SingleLower.ee (-L n))
  have hex : ∀ᶠ n in atTop,∃K : Rule n,ok n K := by
    filter_upwards [he,hcal,hL.eventually_gt_atTop 0,hv'.eventually (lt_mem_nhds hτ)] with n eq hcaln hl hpos
    have hm : 0<m n:=by
      by_contra! h
      have hh : m n=0:=Nat.eq_zero_of_le_zero h
      change 0<(m n:ℝ)/L n at hpos;simp [hh] at hpos
    apply finite_configuration_rule hG hwhite (m n) hτ hl hpos (hQpos n) (he0 n)
    intro z
    apply (joint_diagnostic_pivot hG b (m n) le_rfl (by rw [Fintype.card_fin];exact eq.symm) hm
      (anchorOnly ι) (fun _ _ _=>Subsingleton.elim ..) some (Option.some_injective ι) hwhite (mean 0 z)
      (fun _ _=>rfl) hl (Q n)).trans (hcaln)
  let k (n : ℕ) : Rule n:=if h : ∃ K : Rule n,ok n K then h.choose else Kernel.deterministic (fun _=>(0,⊤)) measurable_const
  have hmk n : IsMarkovKernel (k n) := by
    dsimp only [k];split_ifs with h
    · exact h.choose_spec.1
    · infer_instance
  refine ⟨k,hmk,fun ε hε=>?_⟩
  let C:=configurationBound G τ
  have hlin : Tendsto (fun n=>(1-p n)*C+e n-p n*ε) atTop (𝓝 (-ε)) := by
    have hh:=(((tendsto_const_nhds (x := (1:ℝ))).sub hp).mul_const C |>.add heL).sub (hp.mul_const ε)
    simpa only [sub_self,zero_mul,add_zero,one_mul,zero_sub] using hh
  filter_upwards [hex,hL.eventually_gt_atTop 0,hv'.eventually (lt_mem_nhds hτ),
    hlin.eventually (gt_mem_nhds (neg_lt_zero.mpr hε))] with n hn hl hvn herr
  have ho : ok n (k n) := by dsimp only [k];rw [dite_eq_left hn];exact hn.choose_spec
  refine ⟨ho.2.1,fun B=>?_⟩
  have hpn : 0<p n:=(shrink_spec hτ hvn (zero_lt_one.trans (hQpos n))).1
  have hp1 : p n≤1:=(min_le_left (1/Q n) (τ/v n)).trans ((div_le_one (zero_lt_one.trans (hQpos n))).mpr (hQpos n).le)
  have hb : (configurationValue G τ B+e n)/p n≤configurationValue G τ B+ε := by
    apply (div_le_iff₀ hpn).mpr
    have hC : configurationValue G τ B≤C:=configuration_le_cap hG hτ B
    nlinarith [mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr hp1)]
  apply Experiment.valid_mono (ho.2.2 B) Subset.rfl
  apply ENNReal.ofReal_le_ofReal (sqrt_le_sqrt ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb hl.le

end
end ConfidenceBalls.MultiFace
