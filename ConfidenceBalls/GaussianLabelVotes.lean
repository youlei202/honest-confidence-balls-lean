module

public import ConfidenceBalls.GaussianLabelLimit

/-! The contact tests can be switched on in a deterministic expanding
window. They keep the prescribed testing budget at every dimension,
including sequences approaching the critical ratio at an arbitrary rate.
Every bounded contact perturbation eventually falls within the window. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

private theorem diagonal_budget (Q : ℕ→ℕ→Prop) (h : ∀j,∀ᶠ n in atTop,Q n j) :
    ∃ w : ℕ→ℕ,Tendsto w atTop atTop ∧ ∀ᶠ n in atTop,Q n (w n) := by
  classical
  let S n:=(Finset.range (n+1)).filter (Q n)
  let w n:=if h : (S n).Nonempty then (S n).max' h else 0
  have event (j : ℕ) : ∀ᶠ n in atTop,j∈S n := by
    filter_upwards [eventually_ge_atTop j,h j] with n hn hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq⟩
  refine ⟨w,tendsto_atTop.mpr (fun j=>?_),(event 0).mono (fun n hn=>?_)⟩
  · filter_upwards [event j] with n hn
    dsimp only [w];rw [dite_eq_left ⟨j,hn⟩]
    exact Finset.le_max' _ _ hn
  · dsimp only [w];rw [dite_eq_left ⟨0,hn⟩]
    exact (Finset.mem_filter.mp (Finset.max'_mem (S n) ⟨0,hn⟩)).2

def differenceScore {ρ : Type*} [Fintype ρ] (A : RegistryGram) (X : Data ρ (Fin 2)) := rawScore A (columns some X)

@[fun_prop] theorem measurable_differenceScore {ρ : Type*} [Fintype ρ] (A : RegistryGram) : Measurable (@differenceScore ρ _ A) := by
  apply (measurable_rawScore A).comp
  unfold columns
  fun_prop

theorem difference_score_law {ρ : Type*} [Fintype ρ] {G : Full (Fin 2)} (hG : G.PosSemidef)
    (A : RegistryGram) (θ : E ρ) (M : Matrix ρ (Fin 2) ℝ) :
    (model G (θ,M)).map (differenceScore A)=scoreLaw (MultiFace.diag G) A M := by
  have hh:=observed_marginal hG (MultiFace.mean θ M) (some : Fin 2→Option (Fin 2))
  rw [scoreLaw]
  change (observed G (MultiFace.mean θ M)).map ((rawScore A) ∘ (columns some))=_
  rw [← Measure.map_map (measurable_rawScore A) hh.measurable,hh.map_eq]
  rfl

theorem calibrated_vote (d : ℕ→ℕ) (L : ℕ→ℝ) (hL : Tendsto L atTop atTop)
    {G : Full (Fin 2)} (hG : G.PosDef) {τ α : ℝ} (hτ : 0<τ) (hα : 0<α) (i j : Fin 2) (hij : i≠j) :
    ∃ V : (n : ℕ)→Set (Data (Fin (d n)) (Fin 2)), (∀n,MeasurableSet (V n)) ∧
      (∀n, ∀ θ : E (Fin (d n)), ∀ u : Fin (d n)→ℝ, model G (θ,rankMeans u (registry j)) (V n)≤ENNReal.ofReal (α*exp (-L n))) ∧
      ∀ D : ℝ, ∀ᶠ n in atTop, |(d n:ℝ)-τ*L n|≤D → ∀ θ : E (Fin (d n)), ∀ u : Fin (d n)→ℝ,
        L n*squaredContact τ (MultiFace.diag G) i j-GaussianNorm.normSq u≤D →
        model G (θ,rankMeans u (registry i)) (V n)ᶜ≤ENNReal.ofReal (α*exp (-L n)) := by
  classical
  let CovD:=MultiFace.diag G
  have hCovD : CovD.PosDef:=hG.submatrix (Option.some_injective _)
  obtain ⟨c,_,hb⟩:=registryContact hCovD hτ i j hij
  obtain ⟨A,hA,hsc⟩:=symmetric_normal c.score
  let cut n:=L n*c.score c.point
  let cap n:=α*exp (-L n)
  let Q (n k : ℕ) := |(d n:ℝ)-τ*L n|≤(k:ℝ) →
    (∀u : Fin (d n)→ℝ,L n*c.bias-GaussianNorm.normSq u≤k → (scoreLaw CovD A (rankMeans u (registry i))).real (Ioi (cut n))≤cap n) ∧
    (∀u : Fin (d n)→ℝ,(scoreLaw CovD A (rankMeans u (registry j))).real (Iic (cut n))≤cap n)
  have he (k : ℕ) : ∀ᶠ n in atTop,Q n k := by
    obtain ⟨C,hC,L₀,_,hcal⟩:=gaussian_contact_errors c (0:Fin 2) hτ hCovD hA hsc (k:ℝ) (k:ℝ)
    have root : Tendsto (fun n=>√(L n)) atTop atTop:=Real.tendsto_sqrt_atTop.comp hL
    have hc : Tendsto (fun n=>C/√(L n)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop root
    filter_upwards [hc.eventually (gt_mem_nhds hα),hL.eventually_ge_atTop L₀] with n hn hl
    intro hd
    have hh:=hcal (L n) hl (d n) hd
    have ub:=mul_le_mul_of_nonneg_right hn.le (exp_pos (-L n)).le
    exact ⟨fun u hu=>(hh.1 u hu).trans ub,fun u=>(hh.2 u).trans ub⟩
  obtain ⟨w,hw,hgood⟩:=diagonal_budget Q he
  let active (n : ℕ):=Q n (w n) ∧ |(d n:ℝ)-τ*L n|≤(w n:ℝ)
  let raw (n : ℕ) : Set (Data (Fin (d n)) (Fin 2)):=(differenceScore A) ⁻¹' Iic (cut n)
  let V n:=if active n then raw n else ∅
  have hraw n : MeasurableSet (raw n):=(measurable_differenceScore A) measurableSet_Iic
  have hm n : MeasurableSet (V n):=by dsimp only [V];split_ifs;exact hraw n;exact MeasurableSet.empty
  have prob (n : ℕ) (θ : E (Fin (d n))) (M : Matrix (Fin (d n)) (Fin 2) ℝ) (U : Set ℝ) (hs : MeasurableSet U) :
      model G (θ,M) ((differenceScore A) ⁻¹' U)=ENNReal.ofReal ((scoreLaw CovD A M).real U) := by
    rw [← difference_score_law hG.posSemidef A θ M]
    have hp : IsProbabilityMeasure ((model G (θ,M)).map (differenceScore A)):=
      (Measure.isProbabilityMeasure_map_iff (measurable_differenceScore A).aemeasurable).mpr inferInstance
    rw [ofReal_measureReal (measure_ne_top _ _),Measure.map_apply (measurable_differenceScore A) hs]
  refine ⟨V,hm,?_,?_⟩
  · intro n θ u
    dsimp only [V];split_ifs with ha
    · exact (prob n θ _ _ measurableSet_Iic).trans_le (ENNReal.ofReal_le_ofReal ((ha.1 ha.2).2 u))
    · rw [measure_empty];exact bot_le
  · intro D
    obtain ⟨k,hk⟩:=exists_nat_ge D
    filter_upwards [hw.eventually_ge_atTop k,hgood] with n hn qn
    have hbnd : D≤(w n:ℝ):=hk.trans (by exact_mod_cast hn)
    intro hd θ u hs
    have hact : active n:=⟨qn,hd.trans hbnd⟩
    rw [show V n=raw n by exact ite_eq_left hact]
    have eq : (raw n)ᶜ=(differenceScore A) ⁻¹' Ioi (cut n):=by rw [← compl_Iic];rfl
    rw [eq]
    apply (prob n θ _ _ measurableSet_Ioi).trans_le
    exact ENNReal.ofReal_le_ofReal ((qn hact.2).1 u (by rw [hb];exact hs.trans hbnd))

end
end ConfidenceBalls.Contact
