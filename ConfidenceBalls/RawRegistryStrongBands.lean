module

public import ConfidenceBalls.RawRegistryWindow
public import ConfidenceBalls.RawRegistryVoteCompact
public import ConfidenceBalls.RawRegistryDesignTransfer

/-! Simultaneous Gaussian width bounds for fitting a covariance pilot.
The extra reference band is active at the worked covariance, while coverage
and bounded-contact widths range over the entire compact family. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def windowReferenceLevel (L : ℝ) := adjusted (adjusted (L+log 4))

theorem reference_level_add (L : ℝ) :
    windowReferenceLevel L = L+(log 4+log 8+log 8) := by
  unfold windowReferenceLevel adjusted
  ring

def strongDomain {d : ℕ} (p : StudyDesign d) (N L τ : ℝ) (m : ℕ) (i j : Fin 2)
    (K : Experiment.Rule (Data (Fin d) (Fin 2)) (V d)) :=
  jointDomain p N L τ (inverseStage m) m i j
    (referenceDomain p N L (windowReferenceLevel L) i j Worked.study K)

def strongCap {d : ℕ} (p : StudyDesign d) (N L τ : ℝ) (m : ℕ) (i j : Fin 2) :=
  jointCap p N L τ (inverseStage m) i j (fun g : ReferenceBand => g.2.2)

private theorem reference_bands_eventually (d n : ℕ → ℕ) (L η : ℕ → ℝ) {τ : ℝ}
    (hτ : 0 < τ) (hL : Tendsto L atTop atTop) (hd : Tendsto (fun t => (d t : ℝ)/L t) atTop (𝓝 τ))
    (hη : Tendsto (fun t => L t*η t) atTop (𝓝 0)) (hn : ∀ t, 0 < n t)
    (family : (t : ℕ) → Set (StudyDesign (d t))) (i j : Fin 2)
    (K : (t : ℕ) → Experiment.Rule (Data (Fin (d t)) (Fin 2)) (V (d t))) (hK : ∀ t, IsMarkovKernel (K t))
    (hcov : ∀ t, Experiment.valid (original ((n t : ℝ)⁻¹ • Worked.study)) Prod.fst (K t)
      (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-windowReferenceLevel (L t)))) :
    ∀ᶠ t in atTop, GaussianBands (family t) (n t) meanVector Prod.fst (coverage (twoFaces i j))
      (fun p => referenceDomain p.val (n t : ℝ) (L t) (windowReferenceLevel (L t)) i j Worked.study (K t))
      (fun _ g => g.2.2) (η t) (adjusted (L t+log 4)) := by
  obtain ⟨_, D, hD, hdim⟩ := registry_dimensions d L hτ hL hd
  obtain ⟨he, hLe⟩ := strong_shape hL hη
  have he' : Tendsto (fun t => |η t|) atTop (𝓝 0) := by simpa only [abs_zero] using he.abs
  have hc := hLe.const_mul (shapeCost D)
  have hv := hLe.const_mul (2*D)
  rw [mul_zero] at hc hv
  filter_upwards [hdim, hL.eventually_gt_atTop 0,
    hL.eventually_ge_atTop (log 4+log 8+log 2+1),
    hc.eventually (gt_mem_nhds (log_pos (by norm_num : (1:ℝ)<2))),
    hv.eventually (gt_mem_nhds zero_lt_one),
    he'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with t hdim' hl hlarge hcost hvar hsmall
  let _ := hK t
  apply fitted_reference (hn t) (family t) (L t) (adjusted (L t+log 4)) (η t) i j
    Worked.study Worked.study_pos (K t) (hcov t) hD hl hdim' hsmall.le
  · simpa only [mul_assoc] using hcost.le
  · have hdimCost := mul_le_mul_of_nonneg_right hdim' (abs_nonneg (η t))
    dsimp only [adjusted]
    linarith only [hdimCost, hvar, hlarge, hl]

theorem strong_gaussian_bands (d n : ℕ → ℕ) (L η : ℕ → ℝ) {τ lo top : ℝ}
    (hτ : 0 < τ) (hL : Tendsto L atTop atTop) (hd : Tendsto (fun t => (d t : ℝ)/L t) atTop (𝓝 τ))
    (hη : Tendsto (fun t => L t*η t) atTop (𝓝 0)) (hn : ∀ t, 0 < n t)
    (C : Set (Full (Fin 2))) (hC : IsCompact C) (hPD : ∀ G ∈ C, G.PosDef)
    (family : (t : ℕ) → Set (StudyDesign (d t))) (hfamily : ∀ t, ∀ p : family t, block p.val ∈ C)
    (hlo : 0 < lo) (hshape : ∀ t, ∀ p : family t, BoundedStudy p.val lo top)
    (i j : Fin 2) (hij : i ≠ j)
    (K : (t : ℕ) → Experiment.Rule (Data (Fin (d t)) (Fin 2)) (V (d t))) (hK : ∀ t, IsMarkovKernel (K t))
    (hcov : ∀ t, Experiment.valid (original ((n t : ℝ)⁻¹ • Worked.study)) Prod.fst (K t)
      (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-windowReferenceLevel (L t)))) (m : ℕ) :
    ∀ᶠ t in atTop, GaussianBands (family t) (n t) meanVector Prod.fst (coverage (twoFaces i j))
      (fun p => strongDomain p.val (n t : ℝ) (L t) τ m i j (K t))
      (fun p => strongCap p.val (n t : ℝ) (L t) τ m i j) (η t) (L t+log 4) := by
  let l t := adjusted (L t+log 4)
  have level t : l t = L t+(log 4+log 8) := by dsimp [l, adjusted]; ring
  have ratio : Tendsto (fun t => l t/L t) atTop (𝓝 1) := by
    simpa only [level] using shifted_ratio hL (log 4+log 8)
  have big : ∀ᶠ t in atTop, L t ≤ l t := Eventually.of_forall (fun t => by
    rw [level]; exact le_add_of_nonneg_right (add_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num))))
  have he : 0 < inverseStage m := by unfold inverseStage; positivity
  have hη₀ := (strong_shape hL hη).1
  have base := compact_fitted_ordinary d n L l η hτ hL hd ratio hη₀ hn C hC hPD family hfamily hlo hshape i j hij he he
  let idx (u : Bool) := LabelSelection.selected u i j
  have oracle (u : Bool) := compact_fitted_oracle d n L l η hτ hL hd ratio big hη₀ hn C hC hPD family hfamily hlo hshape (idx u) he
  have vote (u : Bool) : ∀ᶠ t in atTop, ∀ q : family t, fittedVote (n:=n t) (family t) q (L t) (l t)
      τ (η t) m (idx u) (idx (!u)) := by
    have hne : idx u ≠ idx (!u) := by cases u; exact hij; exact hij.symm
    simpa only [level] using compact_fitted_vote d n L η hτ hL hd hη hn C hC hPD family hfamily
      (idx u) (idx (!u)) hne (Nat.cast_nonneg m) (log 4+log 8)
  filter_upwards [base, eventually_all.mpr oracle, eventually_all.mpr vote,
    reference_bands_eventually d n L η hτ hL hd hη hn family i j K hK hcov] with t hbase ho hv hr
  exact joint_fitted (family t) (L t) (L t+log 4) τ (η t) (inverseStage m) (inverseStage m) m i j
    ReferenceBand _ _ (fun p g => reference_mem p.val _ _ _ i j Worked.study (K t) g) hbase ho hv hr

end
end ConfidenceBalls.Raw.Registry
