module

public import ConfidenceBalls.ContactWindowLowerPhysical

/-! The two alternatives give small conditional miss probabilities on the
same box. The true reliability face has a strict full-covariance budget.
The competing face achieves the budget exactly and uses a support-normal
likelihood bound on that box. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian MultiFace TraceGaussian TraceExperiment LabelReflection
open scoped ENNReal Topology

noncomputable section

theorem strict_conditional_window (d : ℕ→ℕ) [∀n,NeZero (d n)] (L : ℕ→ℝ) (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 1)) (P : (n:ℕ)→Set (Fin (d n)→Fin 2→ℝ))
    {F S : Full (Fin 2)} (hF : F.PosDef) (hS : S.PosDef) (hc : divergence F S<1)
    {t : ℕ→DiagnosticMatrix} (ht : Tendsto t atTop (𝓝 (MultiFace.diag S))) (htp : ∀ᶠ n in atTop,(t n).PosDef)
    (k : (n:ℕ)→Experiment.Rule (Matrix (Fin (d n)) (Fin 2) ℝ) (E (Fin (d n)))) [∀n,IsMarkovKernel (k n)]
    {C : ℝ} (hC : 0<C) (hm : ∀ᶠ n in atTop,(C*√(L n))⁻¹≤(rows (Fin (d n)) (t n)).real (P n))
    {a : ℝ} (hf : ∀ᶠ n in atTop,(∫⁻X,failAt (k n) ⊤ (anchorData X) ∂rows (Fin (d n)) (pullStudy F))≤SingleLower.ee (a-L n)) :
    Tendsto (fun n=>((rows (Fin (d n)) (t n)) (P n))⁻¹*
      (∫⁻X in P n,conditionalMiss (k n) (conditionalResidual S) (conditionalWeights S) X ∂rows (Fin (d n)) (t n))) atTop (𝓝 0) := by
  let V:=conditionalResidual S
  let W:=regressionWeight (conditionalWeights S)
  let H n:=regressionCov V (t n) W
  have hp : V.PosDef:=residual_original_positive hS
  have hs : Tendsto H atTop (𝓝 (pullStudy S)):=by
    rw [←regression_original hS]
    exact (show Continuous (fun x : DiagnosticMatrix=>regressionCov V x W) by unfold regressionCov;fun_prop).continuousAt.tendsto.comp ht
  have hpos : ∀ᶠ n in atTop,(H n).PosDef:=htp.mono fun _ h=>regression_pd hp h W
  have hl : 1*divergence (pullStudy F) (pullStudy S)<1:=by rw [one_mul];exact (divergence_relabel hF hS (studyIndex _)).trans_lt hc
  obtain ⟨z,J,hz,hJ,hbound⟩:=strict_full_test d L zero_lt_one hL hd
    (hF.submatrix (studyIndex _).injective) (hS.submatrix (studyIndex _).injective) hl hs hpos
    (fun n X=>failAt (k n) ⊤ (anchorData X)) (fun n=>(measurable_failAt (k n) _).comp measurable_anchorData) (fun _ _=>prob_le_one) hf
  apply normalized_strict_errors d hC hJ hz zero_lt_one hL hd hm
  filter_upwards [hbound,htp] with n hn htn
  apply (setLIntegral_le_lintegral _ _).trans
  rw [conditionalMiss_integral (k n) hp.posSemidef htn.posSemidef]
  exact hn

theorem competing_conditional_window (d : ℕ→ℕ) [∀n,NeZero (d n)] (L r : ℕ→ℝ) (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 1)) (hr : Tendsto r atTop (𝓝 1))
    (hz : Tendsto (fun n=>L n*(1-r n)-log (L n)/2) atTop atTop)
    {G : Full (Fin 2)} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j)
    (P : (n:ℕ)→Set (Fin (d n)→Fin 2→ℝ)) (hP : ∀ᶠ n in atTop,MeasurableSet (P n))
    (k : (n:ℕ)→Experiment.Rule (Matrix (Fin (d n)) (Fin 2) ℝ) (E (Fin (d n)))) [∀n,IsMarkovKernel (k n)]
    {C a : ℝ} (hC : 0<C) (hf : ∀ᶠ n in atTop,∀q≥0,
        (∫⁻X,failAt (k n) ⊤ (anchorData X) ∂rows (Fin (d n)) (pullStudy (fullPrior G j q)))≤SingleLower.ee (a-L n))
    (hm : ∀ᶠ n in atTop,(C*√(L n))⁻¹≤(rows (Fin (d n)) (windowCov ((d n:ℝ)/L n) (r n) (MultiFace.diag G) i j)).real (P n))
    (hs : ∀ᶠ n in atTop,∀X∈P n,
      |(nominalMatrix (((d n:ℝ)/L n)/r n) (MultiFace.diag G) i j*
        (scaledGram (L n) X-windowGram ((d n:ℝ)/L n) (r n) (MultiFace.diag G) i j)).trace|≤C/L n) :
    let v n:=(d n:ℝ)/L n
    let T n:=windowCov (v n) (r n) (MultiFace.diag G) i j
    let F n:=fullPrior G j (windowPrior (v n) (r n) (MultiFace.diag G) i j)
    Tendsto (fun n=>((rows (Fin (d n)) (T n)) (P n))⁻¹*
      (∫⁻X in P n,conditionalMiss (k n) (conditionalResidual (F n)) (conditionalWeights (F n)) X ∂rows (Fin (d n)) (T n))) atTop (𝓝 0) := by
  let D:=MultiFace.diag G
  let v n:=(d n:ℝ)/L n
  let T n:=windowCov (v n) (r n) D i j
  let q n:=windowPrior (v n) (r n) D i j
  let F n:=fullPrior G j (q n)
  let u n:=tiltRatio (v n/r n) D i j
  let M:=|tiltRatio 1 D i j|+1
  let f n:=conditionalMiss (k n) (conditionalResidual (F n)) (conditionalWeights (F n))
  have hD : D.PosDef:=hG.submatrix (Option.some_injective _)
  have hc:=((window_factors_tendsto hD i j hij hd hr).2.2).abs
  change Tendsto (fun n=>((rows (Fin (d n)) (T n)) (P n))⁻¹*(∫⁻X in P n,f n X ∂rows (Fin (d n)) (T n))) atTop (𝓝 0)
  apply normalized_contact_errors (a:=M*C) hC hL hz hm
  filter_upwards [hP,hf,hs,hd.eventually (lt_mem_nhds zero_lt_one),hr.eventually (lt_mem_nhds zero_lt_one),
    hL.eventually_gt_atTop 0,hc.eventually (ge_mem_nhds (lt_add_one _))] with n hpn hfn hsn hvn hrn hln hmn
  have hq : 0≤q n:=div_nonneg (le_max_left ..) (div_pos hvn hrn).le
  have hF : (F n).PosDef:=fullPrior_pd hG j hq
  have hdiag : MultiFace.diag (F n)=D+spike (q n) (registry j):=prior_diag _ _ _
  obtain ⟨hT,_,he,hcost,hnorm⟩:=window_competing_rate hD hvn hrn i j hij
  rw [←hdiag] at hcost hnorm
  have hsmall : (∫⁻X,f n X ∂rows (Fin (d n)) (MultiFace.diag (F n)))≤SingleLower.ee (a-L n):=by
    dsimp only [f]
    have hFd : (MultiFace.diag (F n)).PosSemidef:=(hF.submatrix (Option.some_injective _)).posSemidef
    rw [conditionalMiss_integral (k n) (residual_original_positive hF).posSemidef hFd (conditionalWeights (F n)),regression_original hF]
    exact hfn _ hq
  have hFd : (MultiFace.diag (F n)).PosDef:=hF.submatrix (Option.some_injective _)
  apply (tilted_box_test hFd hT (f n) (measurable_conditionalMiss ..) hpn hln (by simpa only [Fintype.card_fin] using hcost) _).trans
    (mul_le_mul_right hsmall _)
  intro X hx
  simp only [Fintype.card_fin]
  rw [he,hnorm,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  let x:=(nominalMatrix (v n/r n) D i j*(scaledGram (L n) X-windowGram (v n) (r n) D i j)).trace
  have hb : |x|≤C/L n:=hsn X hx
  have hb' : (L n)*|x|≤C:=by simpa only [mul_comm (L n)] using (le_div_iff₀ hln).mp hb
  have hM : |u n|≤M:=hmn
  calc
    (L n)*(-u n*x)≤(L n)*(|u n| * |x|):=mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (by rw [abs_mul,abs_neg])) hln.le
    _=|u n| *((L n)*|x|):=by ring
    _≤M*C:=mul_le_mul hM hb' (mul_nonneg hln.le (abs_nonneg _)) ((abs_nonneg _).trans hM)

end
end ConfidenceBalls.Contact
