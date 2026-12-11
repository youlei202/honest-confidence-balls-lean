module

public import ConfidenceBalls.AnchoredFaces
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Convex.Topology

/-!
# Majority closed form for equally precise independent studies

Consider one trusted study and `K` auxiliary studies, all independent and of
equal unit precision in a finite-dimensional real Hilbert target space `E` of
dimension `d ≥ 1`. Under the model that at least `q` of the `K` auxiliary
studies share the trusted mean, and on any nominal face specifying `q` reliable
auxiliaries, the unit-level enclosing radius is

    D = 1 / √(1 + (2q - K)_+).

When `2q ≤ K` this recovers `AnchoredFaces.at_least_q_radius` (`D = 1`).
When `2q > K` every pair of allowed faces shares the trusted study and at least
`2q - K` auxiliaries, reducing the enclosing radius to `1 / √(1 + 2q - K)`.
Composing with `LowDesign.low_rank_squeeze` yields the corresponding
first-order minimax squeeze in noise units whenever `d(K + 1) = o(L)`.
-/

@[expose] public section

namespace ConfidenceBalls.AnchoredFaces

open Set Real Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

section Geometry

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Latent Euclidean (`L²`) noise space for one trusted study (`none`) and `K`
independent auxiliary studies (`some i`) of equal unit precision. The
observation type `Stack κ E` retains its product norm; only the latent noise
space enters `LowDesign.compatible` and `LowDesign.observationLaw`. -/
abbrev StackNoise (κ E : Type*) := PiLp 2 (fun _ : Option κ => E)

/-- Canonical identification of the latent Euclidean noise stack with the
observation space `Stack κ E`. -/
def stackId : StackNoise κ E →L[ℝ] Stack κ E :=
  ContinuousLinearMap.prod
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Option κ => E) none)
    (ContinuousLinearMap.pi fun i => PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Option κ => E) (some i))

omit [Fintype κ] in
@[simp]
theorem stackId_apply_fst (g : StackNoise κ E) : (stackId g).1 = g none := rfl

omit [Fintype κ] in
@[simp]
theorem stackId_apply_snd (g : StackNoise κ E) (i : κ) : (stackId g).2 i = g (some i) := rfl

/-- Closed-form unit-level enclosing radius `1 / √(1 + (2q - K)_+)` for `K`
equally precise independent auxiliary studies when at least `q` are reliable. -/
def majorityRadius (K q : ℕ) : ℝ :=
  1 / Real.sqrt (1 + max (2 * (q : ℝ) - (K : ℝ)) 0)

theorem majorityRadius_nonneg (K q : ℕ) : 0 ≤ majorityRadius K q := by
  unfold majorityRadius
  positivity

theorem majorityRadius_of_le {K q : ℕ} (h : 2 * q ≤ K) : majorityRadius K q = 1 := by
  have hle : 2 * (q : ℝ) - (K : ℝ) ≤ 0 := by
    have : (2 * q : ℝ) ≤ (K : ℝ) := by exact_mod_cast h
    linarith
  simp [majorityRadius, max_eq_right hle]

theorem majorityRadius_of_gt {K q : ℕ} (h : K < 2 * q) :
    majorityRadius K q = 1 / Real.sqrt (1 + (2 * (q : ℝ) - (K : ℝ))) := by
  have hge : 0 ≤ 2 * (q : ℝ) - (K : ℝ) := by
    have : (K : ℝ) ≤ (2 * q : ℝ) := by exact_mod_cast h.le
    linarith
  simp [majorityRadius, max_eq_left hge]

theorem majorityRadius_eq_nat_sub (K q : ℕ) :
    majorityRadius K q = 1 / Real.sqrt (1 + ((2 * q - K : ℕ) : ℝ)) := by
  unfold majorityRadius
  congr 2
  by_cases h : 2 * q ≤ K
  · have hnat : 2 * q - K = 0 := Nat.sub_eq_zero_of_le h
    have hle : 2 * (q : ℝ) - (K : ℝ) ≤ 0 := by
      have : (2 * q : ℝ) ≤ (K : ℝ) := by exact_mod_cast h
      linarith
    rw [hnat, max_eq_right hle]
    simp
  · push Not at h
    have hge : 0 ≤ 2 * (q : ℝ) - (K : ℝ) := by
      have : (K : ℝ) ≤ (2 * q : ℝ) := by exact_mod_cast h.le
      linarith
    rw [max_eq_left hge, Nat.cast_sub h.le]
    push_cast
    rfl

omit [NormedSpace ℝ E] in
private theorem stackNoise_norm_sq (g : StackNoise κ E) :
    ‖g‖ ^ 2 = ‖g none‖ ^ 2 + ∑ i : κ, ‖g (some i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]

private theorem compatible_stackId_sum_le {z m : Stack κ E} {I : Finset κ}
    (hm : m ∈ face I) (hfit : LowDesign.compatible (stackId (κ := κ) (E := E)) 1 z m) :
    ‖z.1 - m.1‖ ^ 2 + ∑ i ∈ I, ‖z.2 i - m.1‖ ^ 2 ≤ 1 := by
  obtain ⟨g, hg, he⟩ := hfit
  have h1 : g none = z.1 - m.1 := by
    have := congrArg Prod.fst he
    change m.1 + g none = z.1 at this
    exact eq_sub_of_add_eq' this
  have h2 (i : κ) : g (some i) = z.2 i - m.2 i := by
    have := congrFun (congrArg Prod.snd he) i
    change m.2 i + g (some i) = z.2 i at this
    exact eq_sub_of_add_eq' this
  have hsq : ‖g‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg g]
  rw [stackNoise_norm_sq, h1] at hsq
  have hsub : ∑ i ∈ I, ‖z.2 i - m.1‖ ^ 2 ≤ ∑ i : κ, ‖g (some i)‖ ^ 2 := by
    calc
      ∑ i ∈ I, ‖z.2 i - m.1‖ ^ 2 = ∑ i ∈ I, ‖g (some i)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [h2 i, hm i hi]
      _ ≤ ∑ i : κ, ‖g (some i)‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
  linarith

end Geometry

section InnerProduct

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairwise squared distance identity in a real inner product space. -/
private theorem pairwise_norm_sq_eq {ι : Type*} (S : Finset ι) (w : ι → ℝ) (τ : ι → E) (a : E) :
    ∑ i ∈ S, ∑ j ∈ S, w i * w j * ‖τ i - τ j‖ ^ 2 =
      2 * (∑ i ∈ S, w i) * (∑ i ∈ S, w i * ‖τ i - a‖ ^ 2) -
        2 * ‖∑ i ∈ S, w i • (τ i - a)‖ ^ 2 := by
  have hdiff (i j : ι) :
      ‖τ i - τ j‖ ^ 2 =
        ‖τ i - a‖ ^ 2 + ‖τ j - a‖ ^ 2 - 2 * ⟪τ i - a, τ j - a⟫ := by
    have heq : τ i - τ j = (τ i - a) - (τ j - a) := by abel
    rw [heq, norm_sub_sq_real]
    ring
  have hsum :
      ∑ i ∈ S, ∑ j ∈ S, w i * w j * ‖τ i - τ j‖ ^ 2 =
        (∑ i ∈ S, ∑ j ∈ S, w i * w j * ‖τ i - a‖ ^ 2) +
        (∑ i ∈ S, ∑ j ∈ S, w i * w j * ‖τ j - a‖ ^ 2) -
        2 * ∑ i ∈ S, ∑ j ∈ S, ⟪w i • (τ i - a), w j • (τ j - a)⟫ := by
    simp_rw [hdiff, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have h1 :
      ∑ i ∈ S, ∑ j ∈ S, w i * w j * ‖τ i - a‖ ^ 2 =
        (∑ j ∈ S, w j) * (∑ i ∈ S, w i * ‖τ i - a‖ ^ 2) := by
    rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2 :
      ∑ i ∈ S, ∑ j ∈ S, w i * w j * ‖τ j - a‖ ^ 2 =
        (∑ i ∈ S, w i) * (∑ j ∈ S, w j * ‖τ j - a‖ ^ 2) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h3 :
      ∑ i ∈ S, ∑ j ∈ S, ⟪w i • (τ i - a), w j • (τ j - a)⟫ =
        ‖∑ i ∈ S, w i • (τ i - a)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
  rw [hsum, h1, h2, h3]
  ring

private theorem pairwise_norm_sq_le {ι : Type*} (S : Finset ι) (w : ι → ℝ) (τ : ι → E) (a : E) :
    ∑ i ∈ S, ∑ j ∈ S, w i * w j * ‖τ i - τ j‖ ^ 2 ≤
      2 * (∑ i ∈ S, w i) * (∑ i ∈ S, w i * ‖τ i - a‖ ^ 2) := by
  rw [pairwise_norm_sq_eq S w τ a]
  nlinarith [sq_nonneg ‖∑ i ∈ S, w i • (τ i - a)‖]

/-- Every nonempty finite set in a finite-dimensional real Hilbert space has a
smallest enclosing ball whose center lies in the convex hull of its contact
points. -/
private theorem exists_optimal_ball_convex_comb [FiniteDimensional ℝ E]
    (F : Finset E) (hF : F.Nonempty) :
    ∃ (c : E) (ρSq : ℝ) (S : Finset E) (w : E → ℝ),
      0 ≤ ρSq ∧
      (∀ x ∈ F, ‖x - c‖ ^ 2 ≤ ρSq) ∧
      S ⊆ F ∧
      (∀ x ∈ S, ‖x - c‖ ^ 2 = ρSq) ∧
      (∀ x ∈ S, 0 ≤ w x) ∧
      (∑ x ∈ S, w x = 1) ∧
      (∑ x ∈ S, w x • x = c) := by
  classical
  let R (c : E) : ℝ := F.sup' hF fun x => ‖x - c‖ ^ 2
  have hR_le (c : E) (x : E) (hx : x ∈ F) : ‖x - c‖ ^ 2 ≤ R c :=
    Finset.le_sup' (fun y => ‖y - c‖ ^ 2) hx
  have hR_nonneg (c : E) : 0 ≤ R c := by
    obtain ⟨x₀, hx₀⟩ := hF
    exact (sq_nonneg _).trans (hR_le c x₀ hx₀)
  have hR_cont : Continuous R := by
    have haux : ∀ (G : Finset E) (hG : G.Nonempty), Continuous fun c : E => G.sup' hG fun x => ‖x - c‖ ^ 2 := by
      intro G
      refine Finset.cons_induction ?_ ?_ G
      · intro h; exact False.elim (Finset.not_nonempty_empty h)
      · intro a s has ih _
        by_cases hs : s.Nonempty
        · have heq : (fun c : E => (s.cons a has).sup' (Finset.cons_nonempty has) fun x => ‖x - c‖ ^ 2) =
              fun c : E => max (‖a - c‖ ^ 2) (s.sup' hs fun x => ‖x - c‖ ^ 2) := by
            funext c
            exact Finset.sup'_cons hs _
          rw [heq]
          exact Continuous.max (by fun_prop) (ih hs)
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          simpa only [Finset.cons_empty, Finset.sup'_singleton] using
            (by fun_prop : Continuous fun c : E => ‖a - c‖ ^ 2)
    exact haux F hF
  have ⟨x₀, hx₀⟩ := hF
  let M : ℝ := ‖x₀‖ + Real.sqrt (R 0) + 1
  have hM_nonneg : 0 ≤ M := by positivity
  have hball_nonempty : (Metric.closedBall (0 : E) M).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hM_nonneg⟩
  obtain ⟨c, hc_mem, hc_min⟩ :=
    (isCompact_closedBall (0 : E) M).exists_isMinOn hball_nonempty hR_cont.continuousOn
  have hc_global (y : E) : R c ≤ R y := by
    by_cases hy : y ∈ Metric.closedBall (0 : E) M
    · exact hc_min hy
    · have hyn : M < ‖y‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hdist : Real.sqrt (R 0) + 1 < ‖x₀ - y‖ := by
        have htri : ‖y‖ - ‖x₀‖ ≤ ‖x₀ - y‖ := by
          have := norm_sub_norm_le y x₀
          rwa [norm_sub_rev] at this
        dsimp [M] at hyn
        linarith
      have hsq : R 0 < ‖x₀ - y‖ ^ 2 := by
        have h0 : 0 ≤ Real.sqrt (R 0) := Real.sqrt_nonneg _
        have hsq' : (Real.sqrt (R 0) + 1) ^ 2 < ‖x₀ - y‖ ^ 2 :=
          pow_lt_pow_left₀ hdist (by linarith) (by decide)
        rw [add_sq, Real.sq_sqrt (hR_nonneg 0)] at hsq'
        nlinarith
      have h0mem : (0 : E) ∈ Metric.closedBall (0 : E) M := Metric.mem_closedBall_self hM_nonneg
      exact (hc_min h0mem).trans (hsq.le.trans (hR_le y x₀ hx₀))
  let ρSq := R c
  let S : Finset E := F.filter fun x => ‖x - c‖ ^ 2 = ρSq
  have hS_sub : S ⊆ F := Finset.filter_subset _ F
  have hS_nonempty : S.Nonempty := by
    obtain ⟨x, hxF, hxEq⟩ := Finset.exists_mem_eq_sup' hF (fun y => ‖y - c‖ ^ 2)
    exact ⟨x, Finset.mem_filter.mpr ⟨hxF, hxEq.symm⟩⟩
  have hc_hull : c ∈ convexHull ℝ (S : Set E) := by
    by_contra hnot
    let K : Set E := convexHull ℝ (S : Set E)
    have hK_conv : Convex ℝ K := convex_convexHull ℝ (S : Set E)
    have hK_comp : IsCompact K := S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hK_ne : K.Nonempty := by
      obtain ⟨x, hx⟩ := hS_nonempty
      exact ⟨x, subset_convexHull ℝ (S : Set E) hx⟩
    obtain ⟨p, hpK, hp_min⟩ := hK_comp.exists_isMinOn hK_ne (by fun_prop : Continuous fun y : E => ‖y - c‖ ^ 2).continuousOn
    let v : E := p - c
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr fun hpc => hnot (hpc ▸ hpK)
    have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hv_pos (x : E) (hx : x ∈ S) : ‖v‖ ^ 2 ≤ ⟪v, x - c⟫ := by
      have hxK : x ∈ K := subset_convexHull ℝ (S : Set E) hx
      have hge0 : 0 ≤ ⟪v, x - p⟫ := by
        by_contra! hlt
        let a : ℝ := -⟪v, x - p⟫
        have ha : 0 < a := by linarith
        let t : ℝ := min (1 : ℝ) (a / (‖x - p‖ ^ 2 + 1))
        have ht0 : 0 < t := lt_min zero_lt_one (div_pos ha (by positivity))
        have ht1 : t ≤ 1 := min_le_left _ _
        have hmem : (1 - t) • p + t • x ∈ K := hK_conv hpK hxK (by linarith) ht0.le (by ring)
        have hmin : ‖p - c‖ ^ 2 ≤ ‖((1 - t) • p + t • x) - c‖ ^ 2 := hp_min hmem
        have hvec : ((1 - t) • p + t • x) - c = v + t • (x - p) := by
          dsimp [v]; module
        rw [hvec, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht0.le, inner_smul_right] at hmin
        have hta : t * (‖x - p‖ ^ 2 + 1) ≤ a := by
          have : t ≤ a / (‖x - p‖ ^ 2 + 1) := min_le_right _ _
          exact (le_div_iff₀ (by positivity)).mp this
        have hlt_sq : t ^ 2 * ‖x - p‖ ^ 2 < 2 * t * a := by
          nlinarith [sq_nonneg ‖x - p‖]
        change ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 + 2 * (t * ⟪v, x - p⟫) + (t * ‖x - p‖) ^ 2 at hmin
        nlinarith
      have hsplit : x - c = (x - p) + v := by dsimp [v]; abel
      rw [hsplit, inner_add_right, real_inner_self_eq_norm_sq]
      linarith
    -- For each inactive point x ∈ F \ S, ‖x - (c + t • v)‖^2 < ρSq for small t > 0.
    have hinact : ∀ x ∈ F, x ∉ S →
        ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → ‖x - (c + t • v)‖ ^ 2 < ρSq := by
      intro x hxF hxS
      have hlt : ‖x - c‖ ^ 2 < ρSq := lt_of_le_of_ne (hR_le c x hxF) (by
        intro heq
        exact hxS (Finset.mem_filter.mpr ⟨hxF, heq⟩))
      have hcont : ContinuousAt (fun t : ℝ => ‖x - (c + t • v)‖ ^ 2) 0 := by fun_prop
      have h0 : (fun t : ℝ => ‖x - (c + t • v)‖ ^ 2) 0 < ρSq := by simpa using hlt
      obtain ⟨ε, hε, hmem⟩ := Metric.mem_nhds_iff.mp (hcont.eventually (Iio_mem_nhds h0))
      exact ⟨ε, hε, fun t ht0 htε => hmem (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht0] using htε)⟩
    -- Take a single t > 0 small enough for all points in F.
    let δ₀ : ℝ := 1
    have hδ₀ : 0 < δ₀ := zero_lt_one
    have hex_t : ∃ t : ℝ, 0 < t ∧ t < δ₀ ∧ ∀ x ∈ F, x ∉ S → ‖x - (c + t • v)‖ ^ 2 < ρSq := by
      let G := F \ S
      have hG : ∀ x ∈ G, ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → ‖x - (c + t • v)‖ ^ 2 < ρSq :=
        fun x hx => hinact x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2
      choose δ hδpos hδspec using hG
      by_cases hGe : G.Nonempty
      · let dG : ℝ := G.attach.inf' hGe.attach (fun x => δ x.1 x.2)
        have hdG : 0 < dG := by
          obtain ⟨⟨y, hy⟩, _, hyEq⟩ := Finset.exists_mem_eq_inf' hGe.attach (fun x => δ x.1 x.2)
          change 0 < G.attach.inf' hGe.attach (fun x => δ x.1 x.2)
          rw [hyEq]
          exact hδpos y hy
        refine ⟨min δ₀ dG / 2, by positivity, ?_, ?_⟩
        · have : min δ₀ dG ≤ δ₀ := min_le_left _ _
          linarith [lt_min hδ₀ hdG]
        · intro x hxF hxS
          have hxG : x ∈ G := Finset.mem_sdiff.mpr ⟨hxF, hxS⟩
          have hle : dG ≤ δ x hxG :=
            Finset.inf'_le (fun y : {y // y ∈ G} => δ y.1 y.2) (Finset.mem_attach _ ⟨x, hxG⟩)
          have hmin : min δ₀ dG ≤ dG := min_le_right _ _
          exact hδspec x hxG (min δ₀ dG / 2) (by positivity) (by linarith [lt_min hδ₀ hdG])
      · rw [Finset.not_nonempty_iff_eq_empty] at hGe
        refine ⟨δ₀ / 2, by positivity, by linarith, ?_⟩
        intro x hxF hxS
        have : x ∈ G := Finset.mem_sdiff.mpr ⟨hxF, hxS⟩
        simp [hGe] at this
    obtain ⟨t, ht0, htδ, ht_inact⟩ := hex_t
    have hlt_all : ∀ x ∈ F, ‖x - (c + t • v)‖ ^ 2 < ρSq := by
      intro x hxF
      by_cases hxS : x ∈ S
      · have hxc : ‖x - c‖ ^ 2 = ρSq := (Finset.mem_filter.mp hxS).2
        have h1 : ‖x - (c + t • v)‖ ^ 2 =
            ‖x - c‖ ^ 2 - 2 * t * ⟪v, x - c⟫ + t ^ 2 * ‖v‖ ^ 2 := by
          have heq : x - (c + t • v) = (x - c) - t • v := by abel
          rw [heq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht0.le,
            inner_smul_right, real_inner_comm]
          ring
        have hvp : ‖v‖ ^ 2 ≤ ⟪v, x - c⟫ := hv_pos x hxS
        have ht1 : t < 1 := htδ
        have hstep : t * ‖v‖ ^ 2 < 2 * ⟪v, x - c⟫ := by nlinarith
        rw [h1, hxc]
        nlinarith
      · exact ht_inact x hxF hxS
    obtain ⟨x, hxF, hxEq⟩ := Finset.exists_mem_eq_sup' hF (fun y => ‖y - (c + t • v)‖ ^ 2)
    have hRlt : R (c + t • v) < R c := by
      change R (c + t • v) < ρSq
      rw [show R (c + t • v) = ‖x - (c + t • v)‖ ^ 2 from hxEq]
      exact hlt_all x hxF
    exact (not_lt_of_ge (hc_global (c + t • v))) hRlt
  rw [Finset.convexHull_eq] at hc_hull
  obtain ⟨w, hw_nonneg, hw_sum, hw_comb⟩ := hc_hull
  refine ⟨c, ρSq, S, w, hR_nonneg c, fun x hx => hR_le c x hx, hS_sub,
    fun x hx => (Finset.mem_filter.mp hx).2, hw_nonneg, hw_sum, ?_⟩
  unfold Finset.centerMass at hw_comb
  simp [hw_sum] at hw_comb
  exact hw_comb

/-- Key finite upper bound: every finite set of `stackId`-compatible targets
under `allowed q` fits inside a closed ball of radius `majorityRadius K q`. -/
private theorem finite_majority_enclosing [FiniteDimensional ℝ E]
    (q : ℕ) (z : Stack κ E) (F : Finset E)
    (hF : ∀ θ ∈ F, ∃ m ∈ allowed q, LowDesign.compatible (stackId (κ := κ) (E := E)) 1 z m ∧ m.1 = θ) :
    ∃ c : E, ∀ θ ∈ F, dist c θ ≤ majorityRadius (Fintype.card κ) q := by
  classical
  by_cases hne : F.Nonempty
  · obtain ⟨c, ρSq, S, w, hρ0, hF_le, hS_sub, hS_eq, hw0, hw1, hwc⟩ :=
      exists_optimal_ball_convex_comb F hne
    -- Choose an allowed reliability set I(θ) of size ≥ q for each contact point θ ∈ S.
    have hchoose (θ : E) (hθ : θ ∈ S) :
        ∃ I : Finset κ, q ≤ I.card ∧ ‖z.1 - θ‖ ^ 2 + ∑ i ∈ I, ‖z.2 i - θ‖ ^ 2 ≤ 1 := by
      obtain ⟨m, ⟨I, hIq, hmI⟩, hfit, rfl⟩ := hF θ (hS_sub hθ)
      exact ⟨I, hIq, compatible_stackId_sum_le hmI hfit⟩
    choose I hIq hIcost using hchoose
    let A (θ : {x // x ∈ S}) : Finset (Option κ) :=
      insert none ((I θ.1 θ.2).map ⟨some, Option.some_injective κ⟩)
    let obs (j : Option κ) : E := j.elim z.1 z.2
    have hAcost (θ : {x // x ∈ S}) : ∑ j ∈ A θ, ‖θ.1 - obs j‖ ^ 2 ≤ 1 := by
      have hnone : none ∉ (I θ.1 θ.2).map ⟨some, Option.some_injective κ⟩ := by simp
      rw [Finset.sum_insert hnone, Finset.sum_map]
      simp only [obs, Option.elim_none, Option.elim_some, Function.Embedding.coeFn_mk]
      have h1 : ‖θ.1 - z.1‖ ^ 2 = ‖z.1 - θ.1‖ ^ 2 := by rw [norm_sub_rev]
      have h2 : ∑ i ∈ I θ.1 θ.2, ‖θ.1 - z.2 i‖ ^ 2 = ∑ i ∈ I θ.1 θ.2, ‖z.2 i - θ.1‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_sub_rev]
      rw [h1, h2]
      exact hIcost θ.1 θ.2
    -- Every pair of allowed faces overlaps in at least 1 + (2q - K)_+ studies.
    let h : ℝ := max (2 * (q : ℝ) - (Fintype.card κ : ℝ)) 0
    have hAinter (θ₁ θ₂ : {x // x ∈ S}) :
        1 + h ≤ ((A θ₁ ∩ A θ₂).card : ℝ) := by
      have hmap_inter :
          (I θ₁.1 θ₁.2).map ⟨some, Option.some_injective κ⟩ ∩
            (I θ₂.1 θ₂.2).map ⟨some, Option.some_injective κ⟩ =
          ((I θ₁.1 θ₁.2) ∩ (I θ₂.1 θ₂.2)).map ⟨some, Option.some_injective κ⟩ := by
        ext j
        cases j <;> simp
      have hAeq : A θ₁ ∩ A θ₂ =
          insert none (((I θ₁.1 θ₁.2) ∩ (I θ₂.1 θ₂.2)).map ⟨some, Option.some_injective κ⟩) := by
        ext j
        cases j <;> simp [A]
      have hnone : none ∉ ((I θ₁.1 θ₁.2) ∩ (I θ₂.1 θ₂.2)).map ⟨some, Option.some_injective κ⟩ := by simp
      rw [hAeq, Finset.card_insert_of_notMem hnone, Finset.card_map]
      have hunion : (I θ₁.1 θ₁.2 ∪ I θ₂.1 θ₂.2).card ≤ Fintype.card κ :=
        (Finset.card_le_univ _).trans (le_refl _)
      have hinc := Finset.card_union_add_card_inter (I θ₁.1 θ₁.2) (I θ₂.1 θ₂.2)
      have hq1 : q ≤ (I θ₁.1 θ₁.2).card := hIq θ₁.1 θ₁.2
      have hq2 : q ≤ (I θ₂.1 θ₂.2).card := hIq θ₂.1 θ₂.2
      have hnat : (2 * (q : ℝ) - (Fintype.card κ : ℝ)) ≤ (((I θ₁.1 θ₁.2 ∩ I θ₂.1 θ₂.2).card : ℕ) : ℝ) := by
        have h1 : (I θ₁.1 θ₁.2 ∪ I θ₂.1 θ₂.2).card + (I θ₁.1 θ₁.2 ∩ I θ₂.1 θ₂.2).card =
            (I θ₁.1 θ₁.2).card + (I θ₂.1 θ₂.2).card := hinc
        have h2 : 2 * q ≤ Fintype.card κ + (I θ₁.1 θ₁.2 ∩ I θ₂.1 θ₂.2).card := by omega
        have h3 : (2 * q : ℝ) ≤ (Fintype.card κ : ℝ) + ((I θ₁.1 θ₁.2 ∩ I θ₂.1 θ₂.2).card : ℝ) := by
          exact_mod_cast h2
        linarith
      have hmax : h ≤ ((I θ₁.1 θ₁.2 ∩ I θ₂.1 θ₂.2).card : ℝ) :=
        max_le hnat (Nat.cast_nonneg _)
      push_cast
      linarith
    -- Weighted sum over S.attach
    let Sa := S.attach
    have hwa_sum : ∑ x ∈ Sa, w x.1 = 1 := by
      rw [← hw1]
      exact Finset.sum_attach S w
    have hwa_comb : ∑ x ∈ Sa, w x.1 • x.1 = c := by
      rw [← hwc]
      exact Finset.sum_attach S (fun x => w x • x)
    -- Step 1: 1 ≥ ∑_j ∑_{x : j ∈ A x} w x * ‖x - obs j‖^2
    have hstep1 :
        ∑ j : Option κ, ∑ x ∈ Sa.filter (fun x => j ∈ A x), w x.1 * ‖x.1 - obs j‖ ^ 2 ≤ 1 := by
      calc
        ∑ j : Option κ, ∑ x ∈ Sa.filter (fun x => j ∈ A x), w x.1 * ‖x.1 - obs j‖ ^ 2
            = ∑ j : Option κ, ∑ x ∈ Sa, if j ∈ A x then w x.1 * ‖x.1 - obs j‖ ^ 2 else 0 := by
              apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_filter]
        _ = ∑ x ∈ Sa, ∑ j : Option κ, if j ∈ A x then w x.1 * ‖x.1 - obs j‖ ^ 2 else 0 :=
              Finset.sum_comm
        _ = ∑ x ∈ Sa, w x.1 * ∑ j ∈ A x, ‖x.1 - obs j‖ ^ 2 := by
              apply Finset.sum_congr rfl
              intro x _
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
        _ ≤ ∑ x ∈ Sa, w x.1 * 1 := by
              apply Finset.sum_le_sum
              intro x _
              exact mul_le_mul_of_nonneg_left (hAcost x) (hw0 x.1 x.2)
        _ = 1 := by simp [hwa_sum]
    -- Step 2: For each j, (1/2) ∑_{x,y : j ∈ A x ∩ A y} w x w y ‖x - y‖^2 ≤ ∑_{x : j ∈ A x} w x ‖x - obs j‖^2
    have hstep2 (j : Option κ) :
        (1 / 2 : ℝ) * ∑ x ∈ Sa.filter (fun x => j ∈ A x),
          ∑ y ∈ Sa.filter (fun y => j ∈ A y), w x.1 * w y.1 * ‖x.1 - y.1‖ ^ 2 ≤
        ∑ x ∈ Sa.filter (fun x => j ∈ A x), w x.1 * ‖x.1 - obs j‖ ^ 2 := by
      let Sj := Sa.filter (fun x => j ∈ A x)
      have hpj_le : ∑ x ∈ Sj, w x.1 ≤ 1 := by
        calc
          ∑ x ∈ Sj, w x.1 ≤ ∑ x ∈ Sa, w x.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun x _ _ => hw0 x.1 x.2)
          _ = 1 := hwa_sum
      have hpair := pairwise_norm_sq_le Sj (fun x => w x.1) (fun x => x.1) (obs j)
      have hSnonneg : 0 ≤ ∑ x ∈ Sj, w x.1 * ‖x.1 - obs j‖ ^ 2 :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hw0 x.1 x.2) (sq_nonneg _)
      have hmul : 2 * (∑ x ∈ Sj, w x.1) * (∑ x ∈ Sj, w x.1 * ‖x.1 - obs j‖ ^ 2) ≤
          2 * 1 * (∑ x ∈ Sj, w x.1 * ‖x.1 - obs j‖ ^ 2) := by
        nlinarith
      linarith
    -- Step 3: Sum over j and swap sums to bring out (A x ∩ A y).card ≥ 1 + h
    have hstep3 :
        (1 + h) / 2 * ∑ x ∈ Sa, ∑ y ∈ Sa, w x.1 * w y.1 * ‖x.1 - y.1‖ ^ 2 ≤ 1 := by
      have hswap :
          ∑ j : Option κ, ∑ x ∈ Sa.filter (fun x => j ∈ A x),
            ∑ y ∈ Sa.filter (fun y => j ∈ A y), w x.1 * w y.1 * ‖x.1 - y.1‖ ^ 2 =
          ∑ x ∈ Sa, ∑ y ∈ Sa, w x.1 * w y.1 * ‖x.1 - y.1‖ ^ 2 * ((A x ∩ A y).card : ℝ) := by
        calc
          ∑ j : Option κ, ∑ x ∈ Sa.filter (fun x => j ∈ A x),
              ∑ y ∈ Sa.filter (fun y => j ∈ A y), w x.1 * w y.1 * ‖x.1 - y.1‖ ^ 2
              = ∑ j : Option κ, ∑ x ∈ Sa, ∑ y ∈ Sa,
                  if j ∈ A x ∩ A y then w x.1 * w y.1 * ‖x.1 - y.1‖ ^ 2 else 0 := by
                apply Finset.sum_congr rfl
                intro j _
                rw [Finset.sum_filter]
                apply Finset.sum_congr rfl
                intro x _
                by_cases hx : j ∈ A x
                · rw [ite_eq_left hx, Finset.sum_filter]
                  apply Finset.sum_congr rfl
                  intro y _
                  simp [Finset.mem_inter, hx]
                · rw [ite_eq_right hx]
                  symm
                  apply Finset.sum_eq_zero
                  intro y _
                  simp [Finset.mem_inter, hx]
          _ = ∑ x ∈ Sa, ∑ j : Option κ, ∑ y ∈ Sa,
                if j ∈ A x ∩ A y then w x.1 * w y.1 * ‖x.1 - y.1‖ ^ 2 else 0 := Finset.sum_comm
          _ = ∑ x ∈ Sa, ∑ y ∈ Sa, ∑ j : Option κ,
                if j ∈ A x ∩ A y then w x.1 * w y.1 * ‖x.1 - y.1‖ ^ 2 else 0 := by
                apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
          _ = ∑ x ∈ Sa, ∑ y ∈ Sa, w x.1 * w y.1 * ‖x.1 - y.1‖ ^ 2 * ((A x ∩ A y).card : ℝ) := by
                apply Finset.sum_congr rfl
                intro x _
                apply Finset.sum_congr rfl
                intro y _
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                  Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hge :
          (1 + h) * ∑ x ∈ Sa, ∑ y ∈ Sa, w x.1 * w y.1 * ‖x.1 - y.1‖ ^ 2 ≤
            ∑ x ∈ Sa, ∑ y ∈ Sa, w x.1 * w y.1 * ‖x.1 - y.1‖ ^ 2 * ((A x ∩ A y).card : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro y _
        have hterm : 0 ≤ w x.1 * w y.1 * ‖x.1 - y.1‖ ^ 2 :=
          mul_nonneg (mul_nonneg (hw0 x.1 x.2) (hw0 y.1 y.2)) (sq_nonneg _)
        nlinarith [hAinter x y]
      have hsum2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hstep2 j
      rw [← Finset.mul_sum, hswap] at hsum2
      linarith
    -- Step 4: Evaluate the pairwise sum at the center c = ∑ w x • x to get 2 * ρSq
    have hstep4 : ∑ x ∈ Sa, ∑ y ∈ Sa, w x.1 * w y.1 * ‖x.1 - y.1‖ ^ 2 = 2 * ρSq := by
      rw [pairwise_norm_sq_eq Sa (fun x => w x.1) (fun x => x.1) c]
      have hzero : ∑ x ∈ Sa, w x.1 • (x.1 - c) = 0 := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwa_comb, hwa_sum, one_smul,
          sub_self]
      have hrad : ∑ x ∈ Sa, w x.1 * ‖x.1 - c‖ ^ 2 = ρSq := by
        calc
          ∑ x ∈ Sa, w x.1 * ‖x.1 - c‖ ^ 2 = ∑ x ∈ Sa, w x.1 * ρSq := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hS_eq x.1 x.2]
          _ = (∑ x ∈ Sa, w x.1) * ρSq := (Finset.sum_mul _ _ _).symm
          _ = ρSq := by rw [hwa_sum, one_mul]
      rw [hwa_sum, hrad, hzero, norm_zero]
      ring
    -- Conclude (1 + h) * ρSq ≤ 1, hence dist c θ ≤ majorityRadius K q for all θ ∈ F.
    have h1h : 0 < 1 + h := by
      have : 0 ≤ h := le_max_right _ _
      linarith
    have hρ_bound : ρSq ≤ 1 / (1 + h) := by
      rw [hstep4] at hstep3
      rw [le_div_iff₀ h1h]
      linarith
    refine ⟨c, fun θ hθ => ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hsq : ‖θ - c‖ ^ 2 ≤ (majorityRadius (Fintype.card κ) q) ^ 2 := by
      unfold majorityRadius
      rw [div_pow, one_pow, Real.sq_sqrt h1h.le]
      exact (hF_le θ hθ).trans hρ_bound
    nlinarith [norm_nonneg (θ - c), majorityRadius_nonneg (Fintype.card κ) q, hsq]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, fun θ hθ => by simp [hne] at hθ⟩

/-- **Majority closed form (unit noise scale).** For `K` independent auxiliary
studies and one trusted study of equal unit precision in a finite-dimensional
nontrivial real Hilbert space `E`, under the model that at least `q` auxiliaries
are reliable and on any nominal face of `q` auxiliaries, the unit-level
enclosing radius equals `1 / √(1 + (2q - K)_+)`. -/
theorem majority_design_radius [FiniteDimensional ℝ E] [Nontrivial E]
    {q : ℕ} (I : Finset κ) (hI : I.card = q) :
    LowDesign.designRadius (stackId (κ := κ) (E := E)) anchor (allowed q) (face I) 1 =
      majorityRadius (Fintype.card κ) q := by
  classical
  let D := majorityRadius (Fintype.card κ) q
  have hD0 : 0 ≤ D := majorityRadius_nonneg _ _
  -- Upper bound: D ∈ caps stackId anchor (allowed q) (face I) 1
  have hcap : D ∈ LowDesign.caps (stackId (κ := κ) (E := E)) anchor (allowed q) (face I) 1 := by
    refine ⟨hD0, ?_⟩
    intro z _
    let U := {m : Stack κ E // m ∈ allowed q ∧ LowDesign.compatible (stackId (κ := κ) (E := E)) 1 z m}
    by_contra hnone
    have hgeom : ¬ ∃ c : E, ∀ u : U, dist c u.1.1 ≤ D := by
      rintro ⟨c, hc⟩
      exact hnone ⟨c, fun m hm hfit => hc ⟨m, hm, hfit⟩⟩
    obtain ⟨J, _, hJ⟩ := LowerBounds.helly_ball_witness (fun u : U => u.1.1) D hgeom
    obtain ⟨c, hc⟩ := finite_majority_enclosing q z (J.image fun u : U => u.1.1) (by
      intro θ hθ
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hθ
      exact ⟨u.1, u.2.1, u.2.2, rfl⟩)
    exact hJ ⟨c, fun u hu => hc u.1.1 (Finset.mem_image_of_mem _ hu)⟩
  have hbdd : BddBelow (LowDesign.caps (stackId (κ := κ) (E := E)) anchor (allowed q) (face I) 1) :=
    ⟨0, fun _ hr => hr.1⟩
  apply le_antisymm (csInf_le hbdd hcap)
  -- Lower bound: explicit two-face configuration overlapping in exactly h = (2q - K)_+ auxiliaries.
  apply le_csInf ⟨D, hcap⟩
  intro r hr
  let K := Fintype.card κ
  let hnat : ℕ := 2 * q - K
  have hqK : q ≤ K := hI ▸ Finset.card_le_univ I
  have hh_le_q : hnat ≤ q := by omega
  have hqh_le_compl : q - hnat ≤ Iᶜ.card := by
    rw [Finset.card_compl, hI]
    omega
  obtain ⟨A, hAI, hAcard⟩ := Finset.exists_subset_card_eq (hI.symm ▸ hh_le_q)
  obtain ⟨B, hBIc, hBcard⟩ := Finset.exists_subset_card_eq hqh_le_compl
  have hAB : Disjoint A B :=
    Finset.disjoint_left.mpr fun j hjA hjB => Finset.mem_compl.mp (hBIc hjB) (hAI hjA)
  let S₁ : Finset κ := A ∪ B
  have hS₁card : S₁.card = q := by
    rw [Finset.card_union_of_disjoint hAB, hAcard, hBcard]
    omega
  have hIS₁ : I ∩ S₁ = A := by
    ext j
    simp only [S₁, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hjI, hjA | hjB⟩
      · exact hjA
      · exact (Finset.mem_compl.mp (hBIc hjB) hjI).elim
    · intro hjA
      exact ⟨hAI hjA, Or.inl hjA⟩
  -- Pick a unit vector v ∈ E using Nontrivial E
  obtain ⟨x, hx0⟩ := exists_ne (0 : E)
  let v : E := ‖x‖⁻¹ • x
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  have hDeq : D = 1 / Real.sqrt (1 + (hnat : ℝ)) := majorityRadius_eq_nat_sub K q
  have h1h_pos : (0 : ℝ) < 1 + (hnat : ℝ) := by positivity
  let θp : E := D • v
  let θm : E := -θp
  have hθp_sq : ‖θp‖ ^ 2 = 1 / (1 + (hnat : ℝ)) := by
    rw [norm_smul, Real.norm_of_nonneg hD0, hv, mul_one, hDeq, div_pow, one_pow,
      Real.sq_sqrt h1h_pos.le]
  let z : Stack κ E := (0, fun j => if j ∈ I \ S₁ then θp else if j ∈ S₁ \ I then θm else 0)
  let mp : Stack κ E := (θp, fun j => if j ∈ I then θp else z.2 j)
  let mm : Stack κ E := (θm, fun j => if j ∈ S₁ then θm else z.2 j)
  have hmp_face : mp ∈ face I := fun j hj => by simp [mp, hj]
  have hmm_face : mm ∈ face S₁ := fun j hj => by simp [mm, hj]
  have hmp_fit : LowDesign.compatible (stackId (κ := κ) (E := E)) 1 z mp := by
    let gp : StackNoise κ E := WithLp.toLp 2 (Option.elim · (-θp) (fun j => z.2 j - mp.2 j))
    refine ⟨gp, ?_, ?_⟩
    · have hnorm_sq : ‖gp‖ ^ 2 = 1 := by
        rw [stackNoise_norm_sq]
        have hgp0 : ‖gp none‖ ^ 2 = ‖θp‖ ^ 2 := by
          change ‖-θp‖ ^ 2 = ‖θp‖ ^ 2
          rw [norm_neg]
        have hgpj (j : κ) : ‖gp (some j)‖ ^ 2 = if j ∈ A then ‖θp‖ ^ 2 else 0 := by
          change ‖z.2 j - mp.2 j‖ ^ 2 = _
          by_cases hjI : j ∈ I
          · by_cases hjS₁ : j ∈ S₁
            · have hjA : j ∈ A := by rw [← hIS₁]; exact Finset.mem_inter.mpr ⟨hjI, hjS₁⟩
              have hj1 : j ∉ I \ S₁ := by simp [hjS₁]
              have hj2 : j ∉ S₁ \ I := by simp [hjI]
              simp [z, mp, hjI, hjA, hj1, hj2]
            · have hjA : j ∉ A := by rw [← hIS₁]; simp [hjS₁]
              have hj1 : j ∈ I \ S₁ := Finset.mem_sdiff.mpr ⟨hjI, hjS₁⟩
              simp [z, mp, hjI, hjA, hj1]
          · have hjA : j ∉ A := fun h => hjI (hAI h)
            simp [mp, hjI, hjA]
        rw [hgp0]
        simp_rw [hgpj, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          hAcard, hθp_sq]
        field_simp [h1h_pos.ne']
      have hle1 : ‖gp‖ ^ 2 ≤ 1 ^ 2 := by rw [hnorm_sq]; norm_num
      nlinarith [norm_nonneg gp]
    · apply Prod.ext
      · change θp + (-θp) = 0; abel
      · funext j; change mp.2 j + (z.2 j - mp.2 j) = z.2 j; abel
  have hmm_fit : LowDesign.compatible (stackId (κ := κ) (E := E)) 1 z mm := by
    let gm : StackNoise κ E := WithLp.toLp 2 (Option.elim · (-θm) (fun j => z.2 j - mm.2 j))
    refine ⟨gm, ?_, ?_⟩
    · have hnorm_sq : ‖gm‖ ^ 2 = 1 := by
        rw [stackNoise_norm_sq]
        have hgm0 : ‖gm none‖ ^ 2 = ‖θp‖ ^ 2 := by
          change ‖-(-θp)‖ ^ 2 = ‖θp‖ ^ 2
          rw [neg_neg]
        have hgmj (j : κ) : ‖gm (some j)‖ ^ 2 = if j ∈ A then ‖θp‖ ^ 2 else 0 := by
          change ‖z.2 j - mm.2 j‖ ^ 2 = _
          by_cases hjS₁ : j ∈ S₁
          · by_cases hjI : j ∈ I
            · have hjA : j ∈ A := by rw [← hIS₁]; exact Finset.mem_inter.mpr ⟨hjI, hjS₁⟩
              have hj1 : j ∉ I \ S₁ := by simp [hjS₁]
              have hj2 : j ∉ S₁ \ I := by simp [hjI]
              simp [z, mm, hjS₁, hjA, hj1, hj2, θm]
            · have hjA : j ∉ A := fun h => hjI (hAI h)
              have hj1 : j ∉ I \ S₁ := by simp [hjI]
              have hj2 : j ∈ S₁ \ I := Finset.mem_sdiff.mpr ⟨hjS₁, hjI⟩
              simp [z, mm, hjS₁, hjA, hj1, hj2]
          · have hjA : j ∉ A := by rw [← hIS₁]; simp [hjS₁]
            simp [mm, hjS₁, hjA]
        rw [hgm0]
        simp_rw [hgmj, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          hAcard, hθp_sq]
        field_simp [h1h_pos.ne']
      have hle1 : ‖gm‖ ^ 2 ≤ 1 ^ 2 := by rw [hnorm_sq]; norm_num
      nlinarith [norm_nonneg gm]
    · apply Prod.ext
      · change θm + (-θm) = 0; abel
      · funext j; change mm.2 j + (z.2 j - mm.2 j) = z.2 j; abel
  obtain ⟨c, hc⟩ := hr.2 z ⟨mp, hmp_face, hmp_fit⟩
  have h1 : dist c θp ≤ r := hc mp (face_subset hI.ge hmp_face) hmp_fit
  have h2 : dist c θm ≤ r := hc mm (face_subset hS₁card.ge hmm_face) hmm_fit
  have htri : dist θp θm ≤ 2 * r := by
    calc
      dist θp θm ≤ dist θp c + dist c θm := dist_triangle θp c θm
      _ = dist c θp + dist c θm := by rw [dist_comm]
      _ ≤ r + r := add_le_add h1 h2
      _ = 2 * r := by ring
  have hdist : dist θp θm = 2 * D := by
    rw [dist_eq_norm, show θp - θm = (2 : ℝ) • θp by dsimp [θm]; rw [sub_neg_eq_add, two_smul],
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      norm_smul, Real.norm_of_nonneg hD0, hv, mul_one]
  linarith

/-- Scaled majority closed form for common noise standard deviation `σ > 0`
(for example `σ = 1 / √n` in sample units). -/
theorem majority_design_radius_scaled [FiniteDimensional ℝ E] [Nontrivial E]
    {q : ℕ} (I : Finset κ) (hI : I.card = q) {σ : ℝ} (hσ : 0 < σ) :
    LowDesign.designRadius (σ • stackId (κ := κ) (E := E)) anchor (allowed q) (face I) 1 =
      σ * majorityRadius (Fintype.card κ) q := by
  rw [LowDesign.designRadius_noise_scale _ _ (allowed_homogeneous q) (face_homogeneous I) hσ,
    majority_design_radius I hI]

theorem finrank_stackNoise [FiniteDimensional ℝ E] :
    Module.finrank ℝ (StackNoise κ E) = (Fintype.card κ + 1) * Module.finrank ℝ E := by
  have h1 : Module.finrank ℝ (StackNoise κ E) = Module.finrank ℝ (Option κ → E) :=
    (WithLp.linearEquiv 2 ℝ (Option κ → E)).finrank_eq
  rw [h1, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_option,
    smul_eq_mul]

end InnerProduct

section Sequences

variable (Label Target : ℕ → Type*) [∀ n, Fintype (Label n)]
  [∀ n, NormedAddCommGroup (Target n)] [∀ n, InnerProductSpace ℝ (Target n)]
  [∀ n, MeasurableSpace (Target n)] [∀ n, BorelSpace (Target n)]
  [∀ n, FiniteDimensional ℝ (Target n)] [∀ n, Nontrivial (Target n)]

/-- **Statistical majority squeeze (noise units).** Under independent, equally
precise Gaussian studies of dimension `d_n ≥ 1` with `d_n (K_n + 1) = o(L_n)`,
the minimax confidence-ball radius over all randomized procedures is squeezed
around `√(2 L_n) / √(1 + (2 q - K_n)_+)` uniformly over all `q` and nominal
reliability sets `I` of size `q`. -/
theorem majority_squeeze (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hrank : Tendsto (fun n => (((Fintype.card (Label n) + 1) * Module.finrank ℝ (Target n) : ℕ) : ℝ) / L n)
      atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∀ᶠ n in atTop, ∀ (q : ℕ) (I : Finset (Label n)),
      I.card = q →
      let D := majorityRadius (Fintype.card (Label n)) q
      let R := Experiment.radius (LowDesign.observationLaw (stackId (κ := Label n) (E := Target n)))
        anchor (allowed q) (face I) (ENNReal.ofReal (Real.exp (-L n)))
      ENNReal.ofReal ((1 - η) * √(2 * L n) * D) ≤ R ∧
        R ≤ ENNReal.ofReal ((1 + η) * √(2 * L n) * D) := by
  have hrank' : Tendsto (fun n => (Module.finrank ℝ (StackNoise (Label n) (Target n)) : ℝ) / L n)
      atTop (𝓝 0) := by
    simpa only [finrank_stackNoise] using hrank
  filter_upwards [LowDesign.low_rank_squeeze (fun n => StackNoise (Label n) (Target n))
    (fun n => Stack (Label n) (Target n)) Target L hL hrank' hη hη'] with n hn
  intro q I hI
  have he := hn (stackId (κ := Label n) (E := Target n)) anchor (allowed q) (face I)
    (allowed_closed q) (face_subset hI.ge) (allowed_homogeneous q) (face_homogeneous I)
  simpa only [majority_design_radius I hI] using he

/-- Scaled statistical majority squeeze with common noise standard deviation
`σ n > 0` (for example `σ n = 1 / √(N n)`). -/
theorem majority_squeeze_scaled (σ L : ℕ → ℝ) (hσ : ∀ n, 0 < σ n) (hL : Tendsto L atTop atTop)
    (hrank : Tendsto (fun n => (((Fintype.card (Label n) + 1) * Module.finrank ℝ (Target n) : ℕ) : ℝ) / L n)
      atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∀ᶠ n in atTop, ∀ (q : ℕ) (I : Finset (Label n)),
      I.card = q →
      let D := σ n * majorityRadius (Fintype.card (Label n)) q
      let R := Experiment.radius (LowDesign.observationLaw (σ n • stackId (κ := Label n) (E := Target n)))
        anchor (allowed q) (face I) (ENNReal.ofReal (Real.exp (-L n)))
      ENNReal.ofReal ((1 - η) * √(2 * L n) * D) ≤ R ∧
        R ≤ ENNReal.ofReal ((1 + η) * √(2 * L n) * D) := by
  have hrank' : Tendsto (fun n => (Module.finrank ℝ (StackNoise (Label n) (Target n)) : ℝ) / L n)
      atTop (𝓝 0) := by
    simpa only [finrank_stackNoise] using hrank
  filter_upwards [LowDesign.low_rank_squeeze (fun n => StackNoise (Label n) (Target n))
    (fun n => Stack (Label n) (Target n)) Target L hL hrank' hη hη'] with n hn
  intro q I hI
  have he := hn (σ n • stackId (κ := Label n) (E := Target n)) anchor (allowed q) (face I)
    (allowed_closed q) (face_subset hI.ge) (allowed_homogeneous q) (face_homogeneous I)
  simpa only [majority_design_radius_scaled I hI (hσ n)] using he

end Sequences

end
end ConfidenceBalls.AnchoredFaces
