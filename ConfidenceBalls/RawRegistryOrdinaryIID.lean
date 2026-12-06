module

public import ConfidenceBalls.RawRegistryFamily

/-! Exact iid spheres away from contact and all nested iid classes,
with unknown covariance and a common honest confidence ball. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def ordinaryGoal (d : ℕ→ℕ) (L : ℕ→ℝ) (τ : ℝ) : RegistryTarget:=fun Γ b i j W=>iidTarget False Γ d L b τ i j W

theorem ordinary_limits (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j)
    (b : ℕ→ℝ) (hb : ∀t,0≤b t) {W : ℝ} (h : ordinaryGoal d L τ Γ b i j W) :
    (∃s>0,∀ᶠ t in atTop,s≤|b t-threshold Γ τ i j|) ∧ Tendsto (fun t=>closedCurve (diffCov Γ) τ (b t) i j) atTop (𝓝 W) := by
  let G:=diffCov Γ
  let T:=threshold Γ τ i j
  have hG : G.PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  rcases h with ⟨B,hb',hoff,he⟩|⟨hc,_⟩|⟨hI,he⟩
  · have hs : 0 < |B-T|:=abs_pos.mpr (sub_ne_zero.mpr hoff)
    have hB : 0≤B:=le_of_tendsto_of_tendsto' tendsto_const_nhds hb' hb
    have hu : W=closedCurve G τ B i j:=he.trans ((regular_value hG hτ hB i j hij hoff).symm.trans (two_value_formula (0:FactorIndex) hG hτ hB i j))
    exact ⟨⟨|B-T|/2,half_pos hs,((hb'.sub_const T).abs.eventually (lt_mem_nhds (half_lt_self hs))).mono fun _ h=>h.le⟩,
      hu ▸ regular_curve hΓ hτ i j hij b hb hb' hoff⟩
  · exact hc.elim
  · refine ⟨⟨1,one_pos,?_⟩,?_⟩
    · filter_upwards [hI.eventually_ge_atTop (T+1)] with t ht
      exact (show 1≤b t-T by linarith).trans (le_abs_self _)
    · rw [he,← Revealed.pair_gls hΓ i τ]
      exact closed_at_infinity d L b hτ hL hv hG i j hij hb hI

theorem interpret_ordinary (d n : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (i j : Fin 2) (hij : i≠j)
    (moment : (t : ℕ)→Measure (V (d t*3))→Prop) (family : (t : ℕ)→Set (StudyDesign (d t)))
    (m : ℕ→ℕ) (hm : Tendsto m atTop atTop) (K : (t : ℕ)→Experiment.Rule (Fin (n t)→V (d t*3)) (V (d t)))
    (hwidth : ∀ᶠ t in atTop,∀p : family t,∀g : LengthBand,Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) (K t)
      {s | s.1=p ∧ s.2.1∈ordinaryDomain p.val (n t:ℝ) (L t) τ (inverseStage (m t)) i j g}
      (ordinaryCap p.val (n t:ℝ) (L t) τ (inverseStage (m t)) i j g) (SingleLower.ee (-L t))) :
    ∀u : Bool, let a:=LabelSelection.selected u i j; let f:=LabelSelection.selected (!u) i j
      (∀(Γ : Full (Fin 2)),Γ.PosDef→∀(b : ℕ→ℝ),(∀t,0≤b t)→∀W : ℝ,ordinaryGoal d L τ Γ b a f W→
        ∀ε>0, ∀ᶠ t in atTop,∀p : family t,block p.val=Γ→
          Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) (K t)
            {s | s.1=p ∧ s.2.1∈rawShell (d t) (n t:ℝ) (L t) a (b t)}
            (ENNReal.ofReal (√(L t*(W+ε)/(n t:ℝ)))) (SingleLower.ee (-L t))) ∧
      ∀ε>0, ∀ᶠ t in atTop, ∀B≥0,∀p : family t,
        Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) (K t)
          {s | s.1=p ∧ s.2.1∈rawPrefix (d t) (n t:ℝ) (L t) a B}
          (ENNReal.ofReal (√(L t*(envelope (diffCov (block p.val)) τ B a f+ε)/(n t:ℝ)))) (SingleLower.ee (-L t)) := by
  intro u
  let a:=LabelSelection.selected u i j
  let f:=LabelSelection.selected (!u) i j
  have hne : a≠f:=by cases u;exact hij;exact hij.symm
  have hsmall:=inverseStage_tendsto.comp hm
  constructor
  · intro Γ hΓ b hb W ht ε hε
    obtain ⟨⟨s,hs,haway⟩,hcurve⟩:=ordinary_limits d L hτ hL hv hΓ a f hne b hb ht
    filter_upwards [hwidth,hL.eventually_gt_atTop 0,haway,hsmall.eventually (gt_mem_nhds hs),
      hsmall.eventually (gt_mem_nhds (half_pos hε)),hcurve.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))] with t hw hl hsep hs' he hc
    intro p hp
    let g : LengthBand:=(false,u,⟨b t,hb t⟩)
    have hd : ordinaryDomain p.val (n t:ℝ) (L t) τ (inverseStage (m t)) i j g=rawShell (d t) (n t:ℝ) (L t) a (b t):=by
      change (if inverseStage (m t)≤|b t-threshold (block p.val) τ a f| then _ else _)=_
      rw [hp]
      exact ite_eq_left (show inverseStage (m t)≤|b t-threshold Γ τ a f| from hs'.le.trans hsep)
    have hh:=hw p g
    rw [hd] at hh
    apply Experiment.valid_mono hh subset_rfl
    change ENNReal.ofReal (√(L t*(closedCurve (diffCov (block p.val)) τ (b t) a f+inverseStage (m t))/(n t:ℝ)))≤_
    rw [hp]
    change inverseStage (m t)<ε/2 at he
    exact ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show closedCurve (diffCov Γ) τ (b t) a f+inverseStage (m t)≤W+ε by linarith only [he,hc]) hl.le) (Nat.cast_nonneg _)))
  · intro ε hε
    filter_upwards [hwidth,hL.eventually_gt_atTop 0,hsmall.eventually (gt_mem_nhds hε)] with t hw hl he
    intro B hB p
    have hh:=hw p (true,u,⟨B,hB⟩)
    apply Experiment.valid_mono hh subset_rfl
    exact ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl he.le) hl.le) (Nat.cast_nonneg _)))

theorem unknown_ordinary (d n : ℕ→ℕ) (L l η : ℕ→ℝ) {τ lo top : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hr : Tendsto (fun t=>l t/L t) atTop (𝓝 1)) (hη : Tendsto η atTop (𝓝 0)) (hn : ∀t,0<n t)
    (C : Set (Full (Fin 2))) (hC : IsCompact C) (hPD : ∀G∈C,G.PosDef) (family : (t : ℕ)→Set (StudyDesign (d t)))
    (p₀ : (t : ℕ)→family t) (hfamily : ∀t,∀p : family t,block p.val∈C) (hlo : 0<lo) (hshape : ∀t,∀p : family t,BoundedStudy p.val lo top)
    (i j : Fin 2) (hij : i≠j) (moment : (t : ℕ)→Measure (V (d t*3))→Prop) (hGauss : ∀t,moment t (stdGaussian (V (d t*3))))
    (hcal : ∀ᶠ t in atTop,OriginalBands.{0,0} (d t) (n t) (moment t) lo top (η t) (L t) (l t)) :
    FamilyResult (ordinaryGoal d L τ) d n L τ moment family i j := by
  let H (t m : ℕ) (p : family t):=ordinaryDomain p.val (n t:ℝ) (L t) τ (inverseStage m) i j
  let r (t m : ℕ) (p : family t):=ordinaryCap p.val (n t:ℝ) (L t) τ (inverseStage m) i j
  have hf (m : ℕ) : ∀ᶠ t in atTop,GaussianBands (family t) (n t) meanVector Prod.fst (coverage (twoFaces i j)) (H t m) (r t m) (η t) (l t):=by
    have he : 0 < inverseStage m:=by unfold inverseStage;positivity
    exact (compact_fitted_ordinary d n L l η hτ hL hv hr hη hn C hC hPD family hfamily hlo hshape i j hij he he).mono
      fun t ht=>ordinary_gaussian_bands (family t) _ _ _ _ _ _ i j ht
  obtain ⟨m,K,hm,hK,hcov,hw⟩:=transfer_stages d n L l η moment family p₀ hshape i j LengthBand H r hcal hf
  have hu : FamilyUpper (ordinaryGoal d L τ) d n L τ moment family i j:=
    ⟨K,hK,hcov,interpret_ordinary d n L hτ hL hv i j hij moment family m hm K hw⟩
  exact ⟨hu,family_profile_of_upper _ d n L hτ hL hv hn i j hij moment family hGauss
    (fun Γ hΓ b hb W ht=>registry_squared_limit d (fun t=>(n t:ℝ)) L b hτ hL hv (fun t=>by exact_mod_cast hn t) hΓ i j hij hb (iid_target_regime ht)) hu⟩

end
end ConfidenceBalls.Raw.Registry
