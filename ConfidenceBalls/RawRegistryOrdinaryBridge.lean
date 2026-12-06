module

public import ConfidenceBalls.RawRegistryRegularUniform

/-! A common ball on a perturbation of a design, for all nested classes
and every exact shell away from the contact of the limiting design. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

theorem ordinary_on_neighborhood (d : ℕ→ℕ) (N L l a c : ℕ→ℝ) (S : ℕ→Full (Fin 2)) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    (hr : Tendsto (fun n=>l n/L n) atTop (𝓝 1)) (hN : ∀n,0<N n)
    (ha : Tendsto a atTop (𝓝 1)) (hc : Tendsto c atTop (𝓝 1)) (ha₀ : ∀n,0<a n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (hS : ∀n,(S n).PosSemidef)
    (hup : ∀ᶠ n in atTop,(a n•Γ-S n).PosSemidef ∧ c n≤a n) (i j : Fin 2) (hij : i≠j) :
    ∃ K : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (V (d n)),(∀n,IsMarkovKernel (K n)) ∧
      (∀ᶠ n in atTop,Experiment.valid (original ((N n)⁻¹•S n)) Prod.fst (K n) (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-l n))) ∧
      (∀u : Bool, let k:=LabelSelection.selected u i j; let f:=LabelSelection.selected (!u) i j
        ∀ε>0, ∀ᶠ n in atTop, ∀B≥0,∀P : Full (Fin 2),P.PosDef→(P-c n•Γ).PosSemidef→
          Experiment.valid (original ((N n)⁻¹•S n)) Prod.fst (K n) (rawPrefix (d n) (N n) (L n) k B)
            (ENNReal.ofReal (√(L n*(envelope (diffCov P) τ B k f+ε)/N n))) (SingleLower.ee (-l n))) ∧
      ∀u : Bool, let k:=LabelSelection.selected u i j; let f:=LabelSelection.selected (!u) i j
        ∀s>0,∀ε>0,∀ᶠ n in atTop,∀b≥0,s≤|b-threshold Γ τ k f|→∀P : Full (Fin 2),P.PosDef→(P-c n•Γ).PosSemidef→
          Experiment.valid (original ((N n)⁻¹•S n)) Prod.fst (K n) (rawShell (d n) (N n) (L n) k b)
            (ENNReal.ofReal (√(L n*(closedCurve (diffCov P) τ b k f+ε)/N n))) (SingleLower.ee (-l n)) := by
  obtain ⟨K,hK,hh,hn,hshell⟩:=neighborhood_witness d N L l a c S hτ hL hv hr hN ha hc ha₀ hΓ hS hup i j hij
  refine ⟨K,hK,hh,hn,?_⟩
  intro u;dsimp only
  let k:=LabelSelection.selected u i j
  let f:=LabelSelection.selected (!u) i j
  have hne : k≠f:=by cases u;exact hij;exact hij.symm
  let G:=diffCov Γ
  let T:=threshold Γ τ k f
  let F:=fun b=>closedCurve G τ b k f
  let P (n : ℕ) (b W : ℝ):=Experiment.valid (original ((N n)⁻¹•S n)) Prod.fst (K n) (rawShell (d n) (N n/a n) (L n) k b)
    (ENNReal.ofReal (√(L n*W/(N n/a n)))) (SingleLower.ee (-l n))
  have hm : ∀ᶠ n in atTop,∀b≥0,Monotone (P n b):=by
    filter_upwards [hL.eventually_gt_atTop 0] with n hl
    intro b _ q r hqr hq
    exact Experiment.valid_mono hq subset_rfl (ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hqr hl.le) (div_pos (hN n) (ha₀ n)).le)))
  have href : ∀(b : ℕ→ℝ),(∀n,0≤b n)→∀W,ordinaryTarget F (Revealed.pairBound G τ k) b W→∀ε>0,∀ᶠ n in atTop,P n (b n) (W+ε):=by
    intro b hb W hw
    apply hshell u b hb W
    exact hw.elim Or.inl (fun h=>Or.inr (Or.inr h))
  intro s hs ε hε
  have hs₀:=half_pos hs
  have hε₀ : 0<ε/4:=by linarith
  have hε₂:=half_pos hε
  have haε : ∀ᶠ n in atTop,a n*(ε/4)<ε/2:=by
    have H:=ha.mul_const (ε/4)
    rw [one_mul] at H
    exact H.eventually (gt_mem_nhds (by linarith))
  have hcpos:=hc.eventually (lt_mem_nhds one_pos)
  filter_upwards [uniform_ordinary hΓ hτ k f hne P hm href hs₀ hε₀,divide_separation a ha (Eventually.of_forall ha₀) T hs,
    divide_separation c hc hcpos T hs,uniform_dilation hΓ hτ k f hne a c ha hc hs hε₂,haε,hcpos,hL.eventually_gt_atTop 0] with n hbase hda hdc hdiff hsmall hcn hl
  intro b hb hsep D hD hlow
  have hd:=hbase (b/a n) (div_nonneg hb (ha₀ n).le) (hda b hsep)
  have hcsep : b/c n≠T:=by
    intro he
    have h':=hdc b hsep
    rw [he,sub_self,abs_zero] at h'
    linarith
  have htarget:=closed_design_lower hΓ hD hcn hlow hτ hb k f hne hcsep
  have hdif:=hdiff b hb hsep
  have hsum : a n*(F (b/a n)+ε/4)≤closedCurve (diffCov D) τ b k f+ε:=by
    change a n*F (b/a n)≤c n*F (b/c n)+ε/2 at hdif
    change c n*F (b/c n)≤_ at htarget
    linarith only [htarget,hdif,hsmall]
  rw [scalar_shape_shell (d n) (hN n) (ha₀ n) (L n) k b]
  apply Experiment.valid_mono hd subset_rfl
  apply ENNReal.ofReal_le_ofReal (sqrt_le_sqrt ?_)
  have rr:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hl.le) (hN n).le
  change L n*(F (b/a n)+ε/4)/(N n/a n)≤_
  rwa [show L n*(a n*(F (b/a n)+ε/4))/N n=L n*(F (b/a n)+ε/4)/(N n/a n) by field_simp] at rr

end
end ConfidenceBalls.Raw.Registry
