module

public import ConfidenceBalls.RawRegistryStrongBands

/-! The iid rule with an estimated study covariance. A single increasing
stage sequence exhausts the bounded contact perturbations and vanishes
in the radius tolerance for both labels. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

theorem unknown_strong (d n : ℕ → ℕ) (L η : ℕ → ℝ) {τ lo top : ℝ}
    (hτ : 0 < τ) (hL : Tendsto L atTop atTop) (hd : Tendsto (fun t => (d t : ℝ)/L t) atTop (𝓝 τ))
    (hη : Tendsto (fun t => L t*η t) atTop (𝓝 0)) (hn : ∀ t, 0 < n t)
    (C : Set (Full (Fin 2))) (hC : IsCompact C) (hPD : ∀ G ∈ C, G.PosDef)
    (family : (t : ℕ) → Set (StudyDesign (d t))) (p₀ : (t : ℕ) → family t)
    (hfamily : ∀ t, ∀ p : family t, block p.val ∈ C) (hlo : 0 < lo)
    (hshape : ∀ t, ∀ p : family t, BoundedStudy p.val lo top) (i j : Fin 2) (hij : i ≠ j)
    (moment : (t : ℕ) → Measure (V (d t*3)) → Prop)
    (hGauss : ∀ t, moment t (stdGaussian (V (d t*3))))
    (hcal : ∀ᶠ t in atTop, OriginalBands.{0,0} (d t) (n t) (moment t) lo top (η t) (L t) (L t+log 4)) :
    FamilyResult (strongGoal d L τ) d n L τ moment family i j := by
  classical
  let N t := (n t : ℝ)
  have hN t : 0 < N t := by change 0 < (n t : ℝ); exact_mod_cast hn t
  obtain ⟨G, hG, hGC, hGW⟩ := shifted_window_ball d N L hτ hL hd hN Worked.study_pos i j hij (log 4+log 8+log 8)
  simp only [← reference_level_add] at hGC hGW
  let H (t m : ℕ) (p : family t) := strongDomain p.val (N t) (L t) τ m i j (G t)
  let r (t m : ℕ) (p : family t) := strongCap p.val (N t) (L t) τ m i j
  obtain ⟨m, K, hm, hK, hcov, hw⟩ := transfer_stages d n L (fun t => L t+log 4) η moment family p₀ hshape
    i j (JointBand ReferenceBand) H r hcal
    (strong_gaussian_bands d n L η hτ hL hd hη hn C hC hPD family hfamily hlo hshape i j hij G hG hGC)
  have ordinary := interpret_ordinary d n L hτ hL hd i j hij moment family m hm K
    (hw.mono (fun t hh p g => hh p (Sum.inl g)))
  have hsmall := inverseStage_tendsto.comp hm
  have hstage : Tendsto (fun t => (m t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have upper : FamilyUpper (strongGoal d L τ) d n L τ moment family i j := by
    refine ⟨K, hK, hcov, ?_⟩
    intro u
    let k := LabelSelection.selected u i j
    let f := LabelSelection.selected (!u) i j
    refine ⟨?_, (ordinary u).2⟩
    intro Γ hΓ b hb W ht ε hε
    rcases ht with (hfinite | ⟨_, hlayer, hW⟩ | hfar) | ⟨rfl, _, hwindow⟩
    · exact (ordinary u).1 Γ hΓ b hb W (Or.inl hfinite) ε hε
    · let B := threshold Γ τ k f
      have hb' : Tendsto b atTop (𝓝 B) := layer_tendsto hL hlayer
      have hpd := congruence_posDef hΓ (delta_injective (ι:=Fin 2))
      have hv : Tendsto (fun t => oneProgram (diffCov Γ) τ (b t) k) atTop (𝓝 W) := by
        rw [hW]
        exact (scalar_finite d L b hτ hL hd hpd k hb hb').congr
          (fun t => Revealed.finite_value d L hτ hL hd hpd k (hb t))
      obtain ⟨D, hD⟩ := hlayer
      filter_upwards [hw, hD, hstage.eventually_ge_atTop D, hL.eventually_gt_atTop 0,
        hsmall.eventually (gt_mem_nhds (half_pos hε)),
        hv.eventually (gt_mem_nhds (lt_add_of_pos_right W (half_pos hε)))] with t hh hgap hstage' hl he hval
      intro p hp
      let g : NearBand := (u, ⟨b t, hb t⟩)
      have domain : nearDomain p.val (N t) (L t) τ (m t) i j g = rawShell (d t) (N t) (L t) k (b t) := by
        change (if |(d t : ℝ)-τ*L t|+L t*|b t-threshold (block p.val) τ k f| ≤ (m t : ℝ) then _ else ∅) = _
        rw [hp, ite_eq_left (hgap.trans hstage')]
      have hvalid := hh p (Sum.inr (Sum.inl g))
      change Experiment.valid _ _ _ {s : RawState (family t) (moment t) | s.1=p ∧ s.2.1∈nearDomain p.val (N t) (L t) τ (m t) i j g}
        (nearCap p.val (N t) (L t) τ (inverseStage (m t)) i j g) _ at hvalid
      rw [domain] at hvalid
      apply Experiment.valid_mono hvalid subset_rfl
      change ENNReal.ofReal (√(L t*(oneProgram (diffCov (block p.val)) τ (b t) k+inverseStage (m t))/N t)) ≤ _
      rw [hp]
      change inverseStage (m t) < ε/2 at he
      apply ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left _ hl.le) (hN t).le))
      linarith only [he, hval]
    · exact (ordinary u).1 Γ hΓ b hb W (Or.inr (Or.inr hfar)) ε hε
    · filter_upwards [hw, hGW u b hb W hwindow ε hε] with t hh href
      intro p hp
      let cap := ENNReal.ofReal (√(L t*(W+ε)/N t))
      let g : ReferenceBand := (u, ⟨b t, hb t⟩, cap)
      have domain : referenceDomain p.val (N t) (L t) (windowReferenceLevel (L t)) i j Worked.study (G t) g =
          rawShell (d t) (N t) (L t) k (b t) := by
        unfold referenceDomain
        exact ite_eq_left ⟨hp, href⟩
      have hvalid := hh p (Sum.inr (Sum.inr g))
      change Experiment.valid _ _ _ {s : RawState (family t) (moment t) | s.1=p ∧ s.2.1∈referenceDomain p.val (N t) (L t)
        (windowReferenceLevel (L t)) i j Worked.study (G t) g} cap _ at hvalid
      rwa [domain] at hvalid
  exact ⟨upper, family_profile_of_upper _ d n L hτ hL hd hn i j hij moment family hGauss
    (fun Γ hΓ b hb W ht => strong_gaussian_limit d N L b hτ hL hd hN hΓ i j hij hb ht) upper⟩

end
end ConfidenceBalls.Raw.Registry
