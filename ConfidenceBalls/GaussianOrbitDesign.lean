module

public import ConfidenceBalls.GaussianOrbitSlack

/-! Rotating the diagnostic eigenbasis may vary the joint row covariance.
Along convergent designs with the same trusted variance and white
diagnostics, the comparison of configuration values is uniform in the
bias Gram, including unbounded Grams. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem design_cost_difference (τ : ℝ) (G Z T : Full ι) :
    wishartCost τ G T-wishartCost τ Z T=
      (((G⁻¹-Z⁻¹)*T).trace+τ*(log G.det-log Z.det))/2 := by
  rw [Matrix.sub_mul,Matrix.trace_sub];unfold wishartCost;ring

open scoped Matrix.Norms.L2Operator in
theorem design_joint_budget {G : Full ι} (hG : G.PosDef) (Z : ℕ→Full ι)
    (hZ : ∀n,(Z n).PosDef) (hlim : Tendsto Z atTop (𝓝 G)) (hwhite : ∀n,diag (Z n)=1)
    (hanchor : ∀n,Z n none none=G none none) {τ e : ℝ} (hτ : 0<τ) (he : 0<e) :
    ∀ᶠ n in atTop,∀S : Full ι, jointAccept (anchorOnly ι) (Z n) τ 1 S→jointAccept (anchorOnly ι) G τ (1+e) S := by
  by_contra! h
  obtain ⟨φ,hφ,hp⟩:=extraction_of_frequently_atTop h
  choose S hs hn using hp
  choose T hT hst hC using hs
  let q:=Radial.upperRadius τ 0 1
  have hq : 0≤q:=by
    obtain hh:=Radial.upper_gt_mean hτ (k := 0) le_rfl (u := 1) zero_lt_one
    rw [add_zero] at hh;exact hτ.le.trans hh.le
  let b:=q*max (G none none) 1
  have hcap n (i : Option ι) : T n i i≤b := by
    have hc:=hC n
    rw [anchor_penalty] at hc
    have hp' : 0≤((Z (φ n) none none)⁻¹)*(S n-T n) none none:=
      mul_nonneg (inv_nonneg.mpr (hZ _).diag_pos.le) ((hst n).diag_nonneg (i := none))
    have hh:=central_bound_general (hZ _) (hT n) hτ (by linarith : wishartCost τ (Z (φ n)) (T n)≤1) i
    apply hh.trans (mul_le_mul_of_nonneg_left _ hq)
    cases i with
    | none=>rw [hanchor];exact le_max_left ..
    | some i=>have hd:=congrArg (fun A : Matrix ι ι ℝ=>A i i) (hwhite (φ n))
              change Z (φ n) (some i) (some i)=_ at hd
              rw [hd];simp
  have hcube n : T n∈cube (Option ι) b := (cube_iff ..).mpr fun i j=>
    (psd_abs (T n) (hT n).posSemidef i j).trans (by linarith [hcap n i,hcap n j])
  obtain ⟨V,_,ψ,hψ,hconv⟩:=(compact_cube b).tendsto_subseq hcube
  let ξ:=φ ∘ ψ
  have hz:=hlim.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have hi:=continuousAt_matrix_inv G (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hG.det_pos.ne')
  have hf : ContinuousAt (fun z : Full ι × Full ι=>
    (((G⁻¹-z.1⁻¹)*z.2).trace+τ*(log G.det-log z.1.det))/2) (G,V) := by
    have hI:=hi.comp (continuous_fst.continuousAt (x := (G,V)))
    have hd : Continuous (fun z : Full ι × Full ι=>z.1.det):=by fun_prop
    have hl := (hd.continuousAt (x := (G,V))).log hG.det_pos.ne'
    fun_prop
  have hdiff : Tendsto (fun n=>wishartCost τ G (T (ψ n))-wishartCost τ (Z (ξ n)) (T (ψ n))) atTop (𝓝 0) := by
    have hh:=hf.tendsto.comp (hz.prodMk_nhds hconv)
    simpa only [design_cost_difference,Function.comp_def,sub_self,Matrix.zero_mul,Matrix.trace_zero,mul_zero,
      add_zero,zero_div,ξ] using hh
  obtain ⟨n,hh⟩:=(hdiff.eventually (gt_mem_nhds he)).exists
  apply hn (ψ n)
  refine ⟨T (ψ n),hT _,hst _,?_⟩
  have hc:=hC (ψ n)
  rw [anchor_penalty,hanchor] at hc
  rw [anchor_penalty]
  change wishartCost τ G (T (ψ n))-wishartCost τ (Z (φ (ψ n))) (T (ψ n))<e at hh
  linarith

theorem uniform_design_upper {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1)
    (Z : ℕ→Full ι) (hZ : ∀n,(Z n).PosDef) (hlim : Tendsto Z atTop (𝓝 G)) (hw : ∀n,diag (Z n)=1)
    (ha : ∀n,Z n none none=G none none) {τ ε : ℝ} (hτ : 0<τ) (hε : 0<ε) :
    ∀ᶠ n in atTop,∀B : Matrix ι ι ℝ,B.PosSemidef→configurationValue (Z n) τ B≤configurationValue G τ B+ε := by
  let C:=configurationBound G τ
  let e:=ε/(|C|+1)
  have he : 0<e:=div_pos hε (by positivity)
  have heC : e*C≤ε := by
    have hh : e*(|C|+1)=ε:=div_mul_cancel₀ _ (by positivity)
    rw [← hh]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) he.le
  filter_upwards [design_joint_budget hG Z hZ hlim hw ha hτ he] with n hn
  intro B hB
  obtain ⟨⟨S,hj,hd,hs⟩,_⟩:=attained_configuration (hZ n) (hw n) hτ hB
  have hrel : diagnosticAccept τ (1+e) (diag S) B := by
    obtain ⟨T,Y,M,hT,hY,hM,hc⟩:=hd
    exact ⟨T,Y,M,hT,hY,hM,hc.trans (by linarith)⟩
  have h1:=relaxed_configuration hG hwhite hτ (by linarith : 1≤1+e) (hn S hj) hB hrel
  rw [hs] at h1
  have hcap : configurationValue G τ B≤C:=configuration_le_cap hG hτ B
  nlinarith [mul_le_mul_of_nonneg_left hcap he.le]

end
end ConfidenceBalls.MultiFace
