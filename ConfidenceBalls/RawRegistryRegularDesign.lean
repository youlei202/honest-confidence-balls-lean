module

public import ConfidenceBalls.RawRegistryNestedIID

/-! Continuity of the exact-shell curve at ordinary lengths, and the
covariance order needed by a fitted-covariance confidence ball. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

theorem regular_raw_limit (d : ℕ→ℕ) (N L b : ℕ→ℝ) {τ B : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j) (hn : ∀n,0≤b n)
    (hb : Tendsto b atTop (𝓝 B)) (hoff : B≠threshold Γ τ i j) :
    Tendsto (fun n=>rawSquared (d n) (N n) (L n) Γ i j (b n)) atTop (𝓝 (closedCurve (diffCov Γ) τ B i j)) := by
  apply registry_squared_limit d N L b hτ hL hv hN hΓ i j hij hn
  have hB : 0≤B:=le_of_tendsto_of_tendsto' tendsto_const_nhds hb hn
  have hG : (diffCov Γ).PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  exact Or.inl ⟨B,hb,hoff,(two_value_formula (0:FactorIndex) hG hτ hB i j).symm.trans (regular_value hG hτ hB i j hij hoff)⟩

theorem regular_curve {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) {τ B : ℝ} (hτ : 0<τ) (i j : Fin 2) (hij : i≠j)
    (b : ℕ→ℝ) (hn : ∀n,0≤b n) (hb : Tendsto b atTop (𝓝 B)) (hoff : B≠threshold Γ τ i j) :
    Tendsto (fun n=>closedCurve (diffCov Γ) τ (b n) i j) atTop (𝓝 (closedCurve (diffCov Γ) τ B i j)) := by
  classical
  let G:=diffCov Γ
  let x (m : ℕ) (t : ℝ):=rawSquared (designDimension m) 1 (designLevel τ m) Γ i j t
  obtain ⟨hL,hv⟩:=design_level hτ
  have select (n : ℕ) : ∃m : ℕ,n≤m ∧ (b n≠threshold Γ τ i j→|x m (b n)-closedCurve G τ (b n) i j| < inverseStage n) := by
    by_cases hr : b n=threshold Γ τ i j
    · exact ⟨n,le_rfl,fun h=>(h hr).elim⟩
    · have hp : 0 < inverseStage n:=by unfold inverseStage;positivity
      have hh:=regular_raw_limit designDimension (fun _=>1) (designLevel τ) (fun _=>b n) hτ hL hv (fun _=>one_pos) hΓ i j hij (fun _=>hn n) tendsto_const_nhds hr
      obtain ⟨m,hm,hd⟩:=((eventually_ge_atTop n).and (Metric.tendsto_nhds.mp hh _ hp)).exists
      exact ⟨m,hm,fun _=>hd⟩
  choose m hm hfit using select
  have hsub : Tendsto m atTop atTop:=tendsto_atTop_mono hm tendsto_id
  have hreg:=regular_raw_limit (designDimension∘m) (fun _=>1) (designLevel τ∘m) b hτ (hL.comp hsub) (hv.comp hsub) (fun _=>one_pos) hΓ i j hij hn hb hoff
  apply Metric.tendsto_nhds.mpr;intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hreg _ (half_pos hε),hb.eventually (isOpen_compl_singleton.mem_nhds hoff),
    inverseStage_tendsto.eventually (gt_mem_nhds (half_pos hε))] with n hh hne hs
  have hdiff:=(hfit n hne).trans hs
  have htri:=dist_triangle (closedCurve G τ (b n) i j) (x (m n) (b n)) (closedCurve G τ B i j)
  rw [dist_comm (closedCurve G τ (b n) i j) (x (m n) (b n)),Real.dist_eq (x (m n) (b n)) (closedCurve G τ (b n) i j)] at htri
  change dist (x (m n) (b n)) (closedCurve G τ B i j)<ε/2 at hh
  linarith

theorem closed_design_lower {Γ P : Full (Fin 2)} (hΓ : Γ.PosDef) (hP : P.PosDef) {a τ b : ℝ} (ha : 0<a)
    (horder : (P-a•Γ).PosSemidef) (hτ : 0<τ) (hb : 0≤b) (i j : Fin 2) (hij : i≠j) (hoff : b/a≠threshold Γ τ i j) :
    a*closedCurve (diffCov Γ) τ (b/a) i j≤closedCurve (diffCov P) τ b i j := by
  obtain ⟨hL,hv⟩:=design_level hτ
  let d:=designDimension
  let L:=designLevel τ
  let U:=closedCurve (diffCov P) τ b i j
  have hG : (diffCov P).PosDef:=congruence_posDef hP (delta_injective (ι:=Fin 2))
  have hU : 0≤U:=closed_nonneg hG hτ hb i j
  have low:=(regular_raw_limit d (fun _=>1/a) L (fun _=>b/a) hτ hL hv (fun _=>one_div_pos.mpr ha) hΓ i j hij
    (fun _=>div_nonneg hb ha.le) tendsto_const_nhds hoff).const_mul a
  obtain ⟨K,hK,hcov,hw⟩:=calibrated_reference_ball d (fun _=>1) L L hτ hL hv
    (by apply (tendsto_const_nhds (x:=(1:ℝ))).congr';exact (hL.eventually_gt_atTop 0).mono (fun n hn=>(div_self hn.ne').symm))
    (fun _=>one_pos) hP i j hij
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto low
  have hu:=(hw false).1 (fun _=>b) (fun _=>hb) U (Or.inl ⟨b,tendsto_const_nhds,rfl⟩) ε hε
  filter_upwards [hL.eventually_gt_atTop 0,hu] with n hl hv'
  have r:=raw_sphere_order (d n) one_pos hl.le (hΓ.smul ha).posSemidef horder i j b
  rw [scalar_shape_sphere (d n) one_pos ha] at r
  apply r.trans
  have H:=normalized_cap (N:=1) one_pos hl (add_nonneg hU hε.le)
    (show Experiment.radius (original ((1:ℝ)⁻¹•P)) Prod.fst (coverage (twoFaces i j)) (rawShell (d n) 1 (L n) i b) (SingleLower.ee (-L n))≤
      ENNReal.ofReal (√(L n*(U+ε)/1)) from sInf_le ⟨K n,hK n,hcov n,hv'⟩)
  exact H

end
end ConfidenceBalls.Raw.Registry
