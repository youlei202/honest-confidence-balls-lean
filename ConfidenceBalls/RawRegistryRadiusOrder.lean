module

public import ConfidenceBalls.RawRegistryInflation

/-! Honest primary-only bounds make all finite-sample radii finite.
Covariance domination then orders normalized exact and nested risks. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def primary {d : ℕ} (X : Data (Fin d) (Fin 2)) : V d:=WithLp.toLp 2 (fun r=>X r none)

@[fun_prop] theorem measurable_primary {d : ℕ} : Measurable (@primary d) := by unfold primary;fun_prop

theorem finite_radius (d : ℕ) (Γ : Full (Fin 2)) (A H : Set (State (Fin d) (Fin 2))) {δ : ℝ≥0∞} (hδ : 0<δ) :
    Experiment.radius (original Γ) Prod.fst A H δ≠⊤ := by
  let μ:=rows (Fin d) Γ
  let S (n : ℕ):={x : Data (Fin d) (Fin 2) | (n:ℝ)<‖primary x‖}
  have hs n : MeasurableSet (S n):=measurableSet_lt measurable_const measurable_primary.norm
  have hm : Antitone S:=by intro n m h x hx;exact lt_of_le_of_lt (show (n:ℝ)≤m by exact_mod_cast h) (show (m:ℝ)<‖primary x‖ from hx)
  have he : (⋂n,S n)=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    obtain ⟨k,hk⟩:=exists_nat_gt ‖primary x‖
    exact hk.not_ge (mem_iInter.mp h k).le
  have _ : IsProbabilityMeasure μ:=inferInstanceAs (IsProbabilityMeasure (rows (Fin d) Γ))
  have ht:=tendsto_measure_iInter_atTop (μ:=μ) (fun n=>(hs n).nullMeasurableSet) hm ⟨0,measure_ne_top μ _⟩
  rw [he,measure_empty] at ht
  obtain ⟨n,hn⟩:=(ht.eventually (gt_mem_nhds hδ)).exists
  let r:=ENNReal.ofReal (n:ℝ)
  let report (X : Data (Fin d) (Fin 2)):=(primary X,r)
  have hf : Measurable report:=measurable_primary.prodMk measurable_const
  let K:=Kernel.deterministic report hf
  have hK : IsMarkovKernel K:=inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _))
  have hw : Experiment.valid (original Γ) Prod.fst K univ r δ:=by
    intro s _
    have hshift:=shift_rows Γ (rawMean s.1 s.2)
    change (Kernel.deterministic report hf ∘ₘ observed Γ (rawMean s.1 s.2)) (Experiment.failure s.1 r)≤δ
    rw [Measure.deterministic_comp_eq_map,← hshift.map_eq,Measure.map_map hf hshift.measurable,
      Measure.map_apply (hf.comp hshift.measurable) (Experiment.measurable_failure _ _)]
    apply (measure_mono (t:=S n) ?_).trans hn.le
    intro X hx
    have hc : primary (rawMean s.1 s.2+X)=s.1+primary X:=by ext i;change s.1 i+0+X i none=_;rw [add_zero];rfl
    change r<edist (primary (rawMean s.1 s.2+X)) s.1 ∨ r<r at hx
    rw [hc,edist_dist,dist_eq_norm,add_sub_cancel_left] at hx
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg n)).mp (hx.resolve_right (lt_irrefl _)))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sInf_le ⟨K,hK,Experiment.valid_mono hw (subset_univ A) le_top,
    Experiment.valid_mono hw (subset_univ H) le_rfl⟩)

theorem normalized_order (d : ℕ) {N L : ℝ} (hN : 0≤N) (hL : 0≤L) {G S : Full (Fin 2)}
    (hG : G.PosSemidef) (hs : (S-G).PosSemidef) (A H : Set (State (Fin d) (Fin 2))) {δ : ℝ≥0∞} (hδ : 0<δ) :
    N*(Experiment.radius (original G) Prod.fst A H δ).toReal^2/L≤N*(Experiment.radius (original S) Prod.fst A H δ).toReal^2/L := by
  have hh:=ENNReal.toReal_mono (finite_radius d S A H hδ) (inflation_radius hG hs A H δ)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mpr hh) hN) hL

theorem raw_sphere_order (d : ℕ) {N L : ℝ} (hN : 0<N) (hL : 0≤L) {G S : Full (Fin 2)}
    (hG : G.PosSemidef) (hs : (S-G).PosSemidef) (i j : Fin 2) (b : ℝ) :
    rawSquared d N L G i j b≤rawSquared d N L S i j b := by
  apply normalized_order d hN.le hL (hG.smul (inv_nonneg.mpr hN.le)) _ _ _ (ENNReal.ofReal_pos.mpr (exp_pos _))
  simpa only [smul_sub] using hs.smul (inv_nonneg.mpr hN.le)

theorem raw_nested_order (d : ℕ) {N L : ℝ} (hN : 0<N) (hL : 0≤L) {G S : Full (Fin 2)}
    (hG : G.PosSemidef) (hs : (S-G).PosSemidef) (i j : Fin 2) (b : ℝ) :
    rawPrefixSquared d N L G i j b≤rawPrefixSquared d N L S i j b := by
  apply normalized_order d hN.le hL (hG.smul (inv_nonneg.mpr hN.le)) _ _ _ (ENNReal.ofReal_pos.mpr (exp_pos _))
  simpa only [smul_sub] using hs.smul (inv_nonneg.mpr hN.le)

end
end ConfidenceBalls.Raw.Registry
