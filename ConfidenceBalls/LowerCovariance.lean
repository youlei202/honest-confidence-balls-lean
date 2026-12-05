module

public import ConfidenceBalls.LowerAsymptotic

@[expose] public section

/-!
# Low-rank widths for multivariate Gaussian covariance matrices

The geometric radius uses the image of the full covariance square root.
The stochastic comparison uses only its active subspace. Removing the
kernel preserves the entire image of each closed noise ball.
-/

open Set MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal Topology

namespace ConfidenceBalls.LowDesign

section Compression

variable {V O E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup O] [NormedSpace ℝ O]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a closed nominal family the infimum in the paper's nominal
neighborhood is attained at every finite threshold. An empty noise
preimage has infinite extended distance. -/
theorem nominal_compatible_iff_infEDist (A : V →L[ℝ] O) {J : Set O}
    (hJ : IsClosed J) {t : ℝ} (ht : 0 ≤ t) (z : O) :
    (∃ m ∈ J, compatible A t z m) ↔
      Metric.infEDist 0 {g : V | z - A g ∈ J} ≤ ENNReal.ofReal t := by
  let pre := {g : V | z - A g ∈ J}
  have hclosed : IsClosed pre := hJ.preimage (show Continuous (fun g : V ↦ z - A g) by fun_prop)
  constructor
  · rintro ⟨m, hm, g, hg, hz⟩
    have hpre : g ∈ pre := by change z-A g ∈ J; rw [← hz, add_sub_cancel_right]; exact hm
    calc
      _ ≤ edist (0 : V) g := Metric.infEDist_le_edist_of_mem hpre
      _ ≤ _ := by rw [edist_dist, dist_zero_left]; exact ENNReal.ofReal_le_ofReal hg
  · intro h
    change Metric.infEDist 0 pre ≤ ENNReal.ofReal t at h
    have hne : pre.Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro he
      rw [he, Metric.infEDist_empty] at h
      exact ENNReal.ofReal_ne_top (top_le_iff.mp h)
    obtain ⟨g, hg, hmin⟩ := hclosed.exists_infDist_eq_dist hne (0 : V)
    have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [← Metric.infDist, hmin, dist_zero_left, ENNReal.toReal_ofReal ht] at hbound
    exact ⟨z-A g, hg, g, hbound, sub_add_cancel _ _⟩

theorem compatible_compressed (A : V →L[ℝ] O) {t : ℝ} {z m : O} :
    compatible (RankFactor.compressed A) t z m ↔ compatible A t z m := by
  constructor
  · rintro ⟨g, hg, hz⟩
    exact ⟨(g : V), hg, hz⟩
  · rintro ⟨g, hg, hz⟩
    exact ⟨(RankFactor.active A).orthogonalProjectionOnto g,
      ((RankFactor.active A).norm_orthogonalProjectionOnto_apply_le g).trans hg,
      by rw [RankFactor.compressed_apply]; exact hz⟩

theorem designRadius_compressed (A : V →L[ℝ] O) (T : O →L[ℝ] E)
    (M J : Set O) (t : ℝ) :
    designRadius (RankFactor.compressed A) T M J t = designRadius A T M J t := by
  have hc : caps (RankFactor.compressed A) T M J t = caps A T M J t := by
    ext r
    simp only [caps, mem_ofPred_eq, compatible_compressed]
  exact congrArg sInf hc

end Compression

theorem multivariate_observation_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    observationLaw (RankFactor.compressed (RankFactor.sqrtMap S)) =
      fun μ ↦ multivariateGaussian μ S := by
  funext μ
  exact (RankFactor.gaussian_rank_representation μ hS).2.symm

variable (ι E : ℕ → Type*) [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
  [∀ n, TopologicalSpace.SeparableSpace (E n)]

/-- The covariance matrix can vary arbitrarily with the index. The rank
condition includes zero and singular matrices. Both bounds concern the
infimum over all randomized rules in the actual Gaussian experiment. -/
theorem multivariate_low_rank_squeeze
    (S : (n : ℕ) → Matrix (ι n) (ι n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hrank : Tendsto (fun n ↦ ((S n).rank : ℝ)/L n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∀ᶠ n in atTop, ∀ (T : EuclideanSpace ℝ (ι n) →L[ℝ] E n)
      (M J : Set (EuclideanSpace ℝ (ι n))), IsClosed M → J ⊆ M → homogeneous M → homogeneous J →
      let D := designRadius (RankFactor.sqrtMap (S n)) T M J 1
      let R := Experiment.radius (fun μ ↦ multivariateGaussian μ (S n)) T M J (ENNReal.ofReal (exp (-L n)))
      ENNReal.ofReal ((1-η)*√(2*L n)*D) ≤ R ∧ R ≤ ENNReal.ofReal ((1+η)*√(2*L n)*D) := by
  let G (n : ℕ) := ↥(RankFactor.active (RankFactor.sqrtMap (S n)))
  have hr (n : ℕ) : Module.finrank ℝ (G n) = (S n).rank := RankFactor.sqrt_rank (hS n)
  have hc : Tendsto (fun n ↦ (Module.finrank ℝ (G n) : ℝ)/L n) atTop (𝓝 0) := by
    simpa only [hr] using hrank
  filter_upwards [low_rank_squeeze G (fun n ↦ EuclideanSpace ℝ (ι n)) E L hL hc hη hη'] with n hn
  intro T M J hclosed hsub hhom hnom
  dsimp only
  rw [← designRadius_compressed (RankFactor.sqrtMap (S n)) T M J 1]
  simpa only [multivariate_observation_law (hS n)] using
    hn (RankFactor.compressed (RankFactor.sqrtMap (S n))) T M J hclosed hsub hhom hnom

/-- One sequence of rules for the multivariate law works at every level
index and achieves the simultaneous first-order upper bound over faces. -/
theorem multivariate_simultaneous_low_rank [∀ n, CompleteSpace (E n)]
    (S : (n : ℕ) → Matrix (ι n) (ι n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hrank : Tendsto (fun n ↦ ((S n).rank : ℝ)/L n) atTop (𝓝 0)) :
    ∃ κ : (n : ℕ) → (EuclideanSpace ℝ (ι n) →L[ℝ] E n) →
        {M : Set (EuclideanSpace ℝ (ι n)) // IsClosed M} → Experiment.Rule (EuclideanSpace ℝ (ι n)) (E n),
      (∀ n (T : EuclideanSpace ℝ (ι n) →L[ℝ] E n) M, IsMarkovKernel (κ n T M) ∧
        Experiment.valid (fun μ ↦ multivariateGaussian μ (S n)) T
          (κ n T M) M.val ⊤ (ENNReal.ofReal (exp (-L n)))) ∧
      ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n in atTop,
        ∀ (T : EuclideanSpace ℝ (ι n) →L[ℝ] E n) (M : {M : Set (EuclideanSpace ℝ (ι n)) // IsClosed M}),
        homogeneous M.val → ∀ J ⊆ M.val, homogeneous J →
        Experiment.valid (fun μ ↦ multivariateGaussian μ (S n)) T (κ n T M) J
          (ENNReal.ofReal ((1+η)*√(2*L n)*designRadius (RankFactor.sqrtMap (S n)) T M.val J 1))
          (ENNReal.ofReal (exp (-L n))) := by
  let G (n : ℕ) := ↥(RankFactor.active (RankFactor.sqrtMap (S n)))
  have hr (n : ℕ) : Module.finrank ℝ (G n) = (S n).rank := RankFactor.sqrt_rank (hS n)
  have hc : Tendsto (fun n ↦ (Module.finrank ℝ (G n) : ℝ)/L n) atTop (𝓝 0) := by
    simpa only [hr] using hrank
  obtain ⟨κ, hh, hw⟩ := simultaneous_low_rank G (fun n ↦ EuclideanSpace ℝ (ι n)) E L hL hc
  let A (n : ℕ) := RankFactor.compressed (RankFactor.sqrtMap (S n))
  refine ⟨fun n T M ↦ κ n (A n) T M, ?_, ?_⟩
  · intro n T M
    simpa only [A, multivariate_observation_law (hS n)] using hh n (A n) T M
  · intro η hη hη'
    filter_upwards [hw η hη hη'] with n hn
    intro T M hhom J hJM hJ
    rw [← designRadius_compressed (RankFactor.sqrtMap (S n)) T M.val J 1]
    simpa only [A, multivariate_observation_law (hS n)] using
      hn (A n) T M hhom J hJM hJ

end ConfidenceBalls.LowDesign
