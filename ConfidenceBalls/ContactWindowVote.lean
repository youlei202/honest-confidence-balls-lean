module

public import ConfidenceBalls.ContactWindowBudget
public import ConfidenceBalls.GaussianLabelVoting

/-! A bias-independent test with uniform error on the competing face
and on every nominal sequence past the sharp identification window. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

theorem window_vote (d : ℕ→ℕ) (L : ℕ→ℝ) {τ α : ℝ} (hτ : 0<τ) (hα : 0<α) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2) (hij : i≠j) :
    ∃ V : (n : ℕ)→Set (Data (Fin (d n)) (Fin 2)), (∀n,MeasurableSet (V n)) ∧
      (∀n,∀t∈nominal (freeFace j),model G t (V n)≤ENNReal.ofReal (α*exp (-L n))) ∧
      ∀b : ℕ→ℝ,(∀n,0≤b n)→Tendsto (fun n=>windowPosition (d n) (L n) (MultiFace.diag G) i j (b n)) atTop atBot →
        ∀ᶠ n in atTop,∀t∈exactShell (d n) (L n) i (b n),model G t (V n)ᶜ≤ENNReal.ofReal (α*exp (-L n)) := by
  classical
  let C:=MultiFace.diag G
  have hc : C.PosDef:=hG.submatrix (Option.some_injective _)
  obtain ⟨K,hK,htails⟩:=uniform_contact_tails hc hτ i j hij
  let a:=log (2*K/α)
  let ℓ n:=windowLevel (L n) a
  let v (n : ℕ):=(d n:ℝ)/ℓ n
  let A n:=nominalMatrix (v n) C i j
  let h n:=ℓ n*cutHeight (v n) C i j
  let B n:=squaredContact (v n) C i j
  let cap n:=α*exp (-L n)
  let U (n : ℕ) : Set (Data (Fin (d n)) (Fin 2)):=differenceScore (A n) ⁻¹' Iic (h n)
  have hu n : MeasurableSet (U n):=(measurable_differenceScore _) measurableSet_Iic
  let ok n:=∀u : Fin (d n)→ℝ,(scoreLaw C (A n) (rankMeans u (registry j))).real (Iic (h n))≤cap n
  let V n:=if ok n then U n else ∅
  have hh (n : ℕ) (θ : E (Fin (d n))) (M : Matrix (Fin (d n)) (Fin 2) ℝ) (Z : Set ℝ) (hz : MeasurableSet Z) :
      model G (θ,M) (differenceScore (A n) ⁻¹' Z)=ENNReal.ofReal ((scoreLaw C (A n) M).real Z):=by
    rw [← difference_score_law hG.posSemidef (A n) θ M]
    have hp : IsProbabilityMeasure ((model G (θ,M)).map (differenceScore (A n))):=
      (Measure.isProbabilityMeasure_map_iff (measurable_differenceScore _).aemeasurable).mpr inferInstance
    rw [ofReal_measureReal (measure_ne_top _ _),Measure.map_apply (measurable_differenceScore _) hz]
  have events : ∀ᶠ n in atTop,ok n ∧ ∀u : Fin (d n)→ℝ,ℓ n*B n≤GaussianNorm.normSq u →
      (scoreLaw C (A n) (rankMeans u (registry i))).real (Ioi (h n))≤cap n:=by
    have vr : Tendsto v atTop (𝓝 τ):=window_dim d L hL hv
    have hlevels:=window_levels L hL a
    filter_upwards [hL.eventually_gt_atTop 0,hlevels.2.eventually_gt_atTop 0,
      hlevels.1.eventually (le_mem_nhds (by norm_num : (1/4:ℝ)<1)),vr.eventually (le_mem_nhds (half_lt_self hτ)),
      vr.eventually htails,hlevels.2.eventually_ge_atTop (16/τ)] with n hl he hr hv' ht hsize
    have heq : (d n:ℝ)=v n*ℓ n:=(div_mul_cancel₀ _ he.ne').symm
    have hd : τ/8*ℓ n≤((d n:ℝ)-2-2)/2:=by
      have h₁:=mul_le_mul_of_nonneg_right hv' he.le
      have h₂:=(div_le_iff₀ hτ).mp hsize
      change τ/2*ℓ n≤v n*ℓ n at h₁
      rw [←heq] at h₁
      linarith only [h₁,h₂]
    obtain ⟨h₁,h₂⟩:=ht (ℓ n) he (d n) heq hd
    have bound : K/√(ℓ n)*exp (-ℓ n)≤cap n:=prefactor_budget hK hα hl rfl (by
      have hi:=(le_div_iff₀ hl).mp hr
      change L n≤4*windowLevel (L n) a;linarith)
    exact ⟨fun u=>(h₂ u).trans bound,fun u h=>(h₁ u h).trans bound⟩
  refine ⟨V,fun n=>by dsimp only [V];split_ifs;exact hu n;exact MeasurableSet.empty,?_,?_⟩
  · intro n ⟨θ,M⟩ hM
    dsimp only [V];split_ifs with htest
    · have hfalse:=htest (fun r=>M r j)
      rw [rank_face j M hM] at hfalse
      exact (hh n θ M _ measurableSet_Iic).trans_le (ENNReal.ofReal_le_ofReal hfalse)
    · rw [measure_empty];exact bot_le
  · intro b hb hz
    filter_upwards [events,minus_threshold d L b hL hτ hv hc i j hij hb a hz,hL.eventually_gt_atTop 0] with n he hn hl
    intro ⟨θ,M⟩ hm
    have hlen:=square_rank_length hl i M hm.2
    have hpow:=he.2 (fun r=>M r i) (hlen ▸ hn)
    rw [rank_face i M hm.1] at hpow
    rw [show V n=U n from ite_eq_left he.1]
    have hcompl : (U n)ᶜ=differenceScore (A n) ⁻¹' Ioi (h n):=by rw [←compl_Iic];rfl
    rw [hcompl]
    exact (hh n θ M _ measurableSet_Ioi).trans_le (ENNReal.ofReal_le_ofReal hpow)

end
end ConfidenceBalls.Contact
