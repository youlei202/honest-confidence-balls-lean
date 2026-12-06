module

public import ConfidenceBalls.ContactWindowLowerConverse
public import ConfidenceBalls.ContactWindowWitness

/-! No sequence of honest balls at a mixed height below the contact
value can have small physical shell width in the positive logarithmic
window. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian MultiFace TraceGaussian TraceExperiment LabelReflection
open scoped ENNReal Topology

noncomputable section

theorem positive_rule_impossible (d : ℕ→ℕ) [∀n,NeZero (d n)] (L b : ℕ→ℝ) (hLp : ∀n,0<L n) (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 1)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2) (hij : i≠j) (hn : ∀n,0≤b n) (hb : Tendsto b atTop (𝓝 (squaredContact 1 (MultiFace.diag G) i j)))
    (hz : Tendsto (fun n=>windowPosition (d n) (L n) (MultiFace.diag G) i j (b n)) atTop atTop)
    {c : ℝ} (hc : 0≤c) (hw : c<mixedProgram G 1 (squaredContact 1 (MultiFace.diag G) i j) i j)
    (hfe : ∀n,Experiment.feasible (model (σ:=Fin (d n)) G) Prod.fst (coverage (twoFaces i j))
      (nominal (freeFace i) ∩ Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) (spike (b n) (registry i)))
      (ENNReal.ofReal (√(L n*c))) (SingleLower.ee (-L n))) : False := by
  let D:=MultiFace.diag G
  let H:=point 1 D i j
  let v n:=(d n:ℝ)/L n
  let r n:=testingExponent (v n) D i j (b n)
  let T n:=windowCov (v n) (r n) D i j
  let q n:=windowPrior (v n) (r n) D i j
  let F n:=fullPrior G j (q n)
  let q₀:=priorVariance 1 D H (registry j)
  let F₀:=fullPrior G j q₀
  have hD : D.PosDef:=hG.submatrix (Option.some_injective _)
  have hH : H.PosDef:=(point_spec hD zero_lt_one i j hij).1
  have hq₀ : 0≤q₀:=div_nonneg (le_max_left ..) zero_le_one
  have hF₀ : F₀.PosDef:=fullPrior_pd hG j hq₀
  have hv : ∀n,0<v n:=fun n=>div_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (d n))) (hLp n)
  have hr : Tendsto r atTop (𝓝 1):=testing_tendsto_one zero_lt_one hD i j hij hd hb (Eventually.of_forall hn)
  have hrpos:=hr.eventually (lt_mem_nhds zero_lt_one)
  have hT : ∀ᶠ n in atTop,(T n).PosDef:=hrpos.mono fun n h=>(window_competing_rate hD (hv n) h i j hij).1
  have hF : ∀ᶠ n in atTop,(F n).PosDef:=hrpos.mono fun n h=>fullPrior_pd hG j (div_nonneg (le_max_left ..) (div_pos (hv n) h).le)
  have ⟨hTc,hqc,_⟩:=window_factors_tendsto hD i j hij hd hr
  have hFc : Tendsto F atTop (𝓝 F₀):=tendsto_const_nhds.add (hqc.smul_const _)
  have hGram : Tendsto (fun n=>windowGram (v n) (r n) D i j) atTop (𝓝 H):=by
    have hh := hd.smul hTc
    rw [one_smul] at hh
    exact hh.congr' (hrpos.mono fun n h=>(window_competing_rate hD (hv n) h i j hij).2.2.1)
  obtain ⟨S,V,a,Q,hS,hV,hs,hVd,ha,ha',hQ,hcost,heV,hval⟩:=mixed_witness hG i j hij hc hw
  obtain ⟨R,W⟩:=matched_parameters hV hH hVd heV
  let p : Fin 2→ℝ:=![a,1-a]
  let res : ℕ→Fin 2→Matrix Unit Unit ℝ:=fun n=>![conditionalResidual S,conditionalResidual (F n)]
  let A : Fin 2→Matrix Unit Unit ℝ:=![conditionalResidual S,conditionalResidual V]
  let w : ℕ→Fin 2→Fin 2→ℝ:=fun n=>![conditionalWeights S,conditionalWeights (F n)]
  let w₀ : Fin 2→Fin 2→ℝ:=![conditionalWeights S,conditionalWeights V]
  have hwc : Tendsto w atTop (𝓝 w₀):=by
    apply tendsto_pi_nhds.mpr;intro j;fin_cases j
    · exact tendsto_const_nhds
    · change Tendsto (fun n=>conditionalWeights (F n)) atTop (𝓝 (conditionalWeights V))
      rw [W];exact (conditional_factors_continuous hF₀).2.tendsto.comp hFc
  have hres (j : Fin 2) : Tendsto (fun n=>res n j) atTop (𝓝 (A j)):=by
    fin_cases j
    · exact tendsto_const_nhds
    · change Tendsto (fun n=>conditionalResidual (F n)) atTop (𝓝 (conditionalResidual V))
      rw [R];exact (conditional_factors_continuous hF₀).1.tendsto.comp hFc
  obtain ⟨x,hx,hxgap⟩:=two_regression_gap hS hs hVd hval
  choose k hk hwide hmiss using fun n=>physical_window_rule (hLp n) hG i j (hfe n)
  let _ (n : ℕ) : IsMarkovKernel (k n) := hk n
  obtain ⟨C,P,hC,hbox⟩:=actual_window_boxes d L b zero_lt_one hL hd hD i j hij hb (Eventually.of_forall hn)
  have Cpos : 0<C:=zero_lt_one.trans_le hC
  have hmass:=hbox.mono (fun n h=>h.2.1)
  have hprob : ∀ᶠ n in atTop,(rows (Fin (d n)) (T n)) (P n)≠0:=by
    filter_upwards [hmass] with n hh
    exact fun he=>by
      have hzero : (rows (Fin (d n)) (T n)).real (P n)=0:=by rw [measureReal_def,he,ENNReal.toReal_zero]
      exact (inv_pos.mpr (mul_pos Cpos (sqrt_pos.mpr (hLp n)))).not_ge (hh.trans_eq hzero)
  have hwidth : Tendsto (fun n=>((rows (Fin (d n)) (T n)) (P n))⁻¹*
      (∫⁻X in P n,wideAt (k n) (ENNReal.ofReal (√(L n*c))) X ∂rows (Fin (d n)) (T n))) atTop (𝓝 0):=by
    apply normalized_contact_errors (r:=r) (a:=C) Cpos hL hz hmass (k:=log 3)
    filter_upwards [hbox] with n h
    have bound (X : Matrix (Fin (d n)) (Fin 2) ℝ) :
        wideAt (k n) (ENNReal.ofReal (√(L n*c))) X ≤ 1 := prob_le_one
    rw [mul_comm (L n) (r n)]
    exact h.2.2.2 _ (measurable_wideAt (k n) _) bound _ (hwide n)
  have small₀ := strict_conditional_window d L hL hd P (fullPrior_pd hG i hQ) hS hcost
    (hs ▸ hTc) hT k Cpos hmass (Eventually.of_forall fun n=>hmiss n i (Or.inl rfl) Q hQ)
  have small₁ := competing_conditional_window d L r hL hd hr hz hG i j hij P (hbox.mono fun _ h=>h.1) k Cpos
    (Eventually.of_forall fun n=>hmiss n j (Or.inr rfl)) hmass (hbox.mono fun _ h X hx=>(h.2.2.1 X hx).1)
  apply conditional_contradiction d L (SingleLower.dimension_tendsto d L zero_lt_one hL hd) T P k res w p x
  · intro j;fin_cases j;exact ha;exact sub_nonneg.mpr ha'
  · simp [p,Fin.sum_univ_two]
  · exact hres
  · intro j;fin_cases j;exact (residual_original_positive hS).posSemidef;exact (residual_original_positive hV).posSemidef
  · filter_upwards [hF] with n hp;intro j;fin_cases j;exact (residual_original_positive hS).posSemidef;exact (residual_original_positive hp).posSemidef
  · exact hx
  · exact hprob
  · exact hwidth
  · intro j;fin_cases j;exact small₀;exact small₁
  · apply moving_box_gap d L hL hd P hGram (C:=C) _ p x hwc hc hxgap
    exact hbox.mono fun _ h X hx=>(h.2.2.1 X hx).2

end
end ConfidenceBalls.Contact
