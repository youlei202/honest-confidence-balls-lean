module

public import ConfidenceBalls.SingleUpperEmbedding
public import ConfidenceBalls.SingleAchievability
public import ConfidenceBalls.SingleLowerCore

/-! Uniform sharpness on the entire nonnegative bias axis. The sphere
converse at diverging biases follows by adding one independent coordinate. -/

@[expose] public section

namespace ConfidenceBalls.SingleUpper

open MeasureTheory ProbabilityTheory Set Real Filter OneSource
open scoped ENNReal Topology

noncomputable section

def shellRadius (d : ℕ) (L B : ℝ) : ℝ≥0∞ :=
  Experiment.radius (fun p : Vec d × Vec d => law p.1 p.2) Prod.fst Set.univ
    {p | ‖p.2‖^2/L=B} (ENNReal.ofReal (exp (-L)))

def nestedRadius (d : ℕ) (L B : ℝ) : ℝ≥0∞ :=
  Experiment.radius (fun p : Vec d × Vec d => law p.1 p.2) Prod.fst Set.univ
    {p | ‖p.2‖^2/L≤B} (ENNReal.ofReal (exp (-L)))

def scaledSquare (L : ℝ) (r : ℝ≥0∞) := r.toReal^2/L

theorem dimension_large (d : ℕ → ℕ) {L : ℕ → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n => (d n:ℝ)/L n) atTop (𝓝 τ)) :
    ∀ᶠ n in atTop, 2 ≤ d n := by
  filter_upwards [hd.eventually_const_lt (show τ/2<τ by linarith),hL.eventually_gt_atTop (4/τ),
    hL.eventually_gt_atTop 0] with n hn hLn hpos
  have ht := (lt_div_iff₀ hpos).1 hn
  have h := (div_lt_iff₀ hτ).1 hLn
  exact_mod_cast (show (2:ℝ) ≤ d n by nlinarith only [ht,h])

private theorem pred_dim (d : ℕ → ℕ) {L : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hL : Tendsto L atTop atTop) (hd : Tendsto (fun n => (d n:ℝ)/L n) atTop (𝓝 τ)) :
    Tendsto (fun n => ((d n-1:ℕ):ℝ)/L n) atTop (𝓝 τ) ∧
    Tendsto (fun n => ((d n-1+1:ℕ):ℝ)/L n) atTop (𝓝 τ) := by
  have hs : ∀ᶠ n in atTop, d n-1+1=d n := (dimension_large d hτ hL hd).mono fun n hn => by omega
  have hrec : Tendsto (fun n => 1/L n) atTop (𝓝 0) := by simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hL
  constructor
  · have h := hd.sub hrec
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hs] with n hn
    simp only [← sub_div]
    rw [Nat.cast_sub (show 1 ≤ d n by omega),Nat.cast_one]
  · apply hd.congr'
    filter_upwards [hs] with n hn
    rw [hn]

theorem shell_le_nested (d : ℕ) (L B : ℝ) : shellRadius d L B ≤ nestedRadius d L B :=
  Experiment.radius_mono Subset.rfl (fun _ hp => le_of_eq hp) _

theorem sandwich {d : ℕ} (hd : 2 ≤ d) {L : ℝ} (hL : 0 < L) (B : ℝ) :
    nestedRadius d L B ≠ ⊤ ∧ scaledSquare L (shellRadius d L B) ≤ scaledSquare L (nestedRadius d L B) ∧
      scaledSquare L (nestedRadius d L B) ≤ widthSq (d-1) L B := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 2 k]
  have hu := radius_upper (k := k+1) hL B
  have hN : nestedRadius (k+2) L B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hS := ENNReal.toReal_mono hN (shell_le_nested (k+2) L B)
  have hU := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hU
  have hv := finiteValue_nonneg (dim_pos (k := k+1) hL) (dim_le (k+1) hL) (jointLevel L)
    (2*Radial.upperRadius (((k+2:ℕ):ℝ)/L) (B/2) (diagLevel L)+1/L)
  refine ⟨hN,div_le_div_of_nonneg_right ((sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).2 hS) hL.le,?_⟩
  apply (div_le_iff₀ hL).2
  have hsq := (sq_le_sq₀ ENNReal.toReal_nonneg (sqrt_nonneg _)).2 hU
  change 0 ≤ widthSq (k+1) L B at hv
  rw [sq_sqrt (mul_nonneg hL.le hv)] at hsq
  change (nestedRadius (k+2) L B).toReal^2 ≤ widthSq (k+1) L B*L
  exact (mul_comm L _ ▸ hsq)

private theorem scale_lower {d : ℕ} (hd : 2 ≤ d) {L B w : ℝ} (hL : 0 < L) (hw : 0 ≤ w)
    (hr : ENNReal.ofReal √(L*w) ≤ shellRadius d L B) :
    w ≤ scaledSquare L (shellRadius d L B) := by
  have hfin := ((shell_le_nested d L B).trans_lt (lt_top_iff_ne_top.mpr (sandwich hd hL B).1)).ne
  have h := ENNReal.toReal_mono hfin hr
  rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at h
  have hsq := (sq_le_sq₀ (sqrt_nonneg _) ENNReal.toReal_nonneg).2 h
  rw [sq_sqrt (mul_nonneg hL.le hw)] at hsq
  exact (le_div_iff₀ hL).2 (by linarith)

theorem profile_pos {τ B : ℝ} (hτ : 0 < τ) (hB : 0 ≤ B) : 0 < profile τ B := by
  have h := (profile_strictMono hτ).monotoneOn (show 0 ∈ Ici (0:ℝ) from le_rfl) hB hB
  linarith [trusted_gt hτ,zero_bias_gap hτ]

/-- Every tolerance is attained on convergent sequences of bias amplitudes
simultaneously for the minimax lower bound and the common rule's width. -/
theorem along_bounded (d : ℕ → ℕ) {L B : ℕ → ℝ} {τ b e : ℝ} (hτ : 0 < τ)
    (hL : Tendsto L atTop atTop) (hd : Tendsto (fun n => (d n:ℝ)/L n) atTop (𝓝 τ))
    (hB : Tendsto B atTop (𝓝 b)) (hnB : ∀ᶠ n in atTop, 0 ≤ B n) (hb : 0 ≤ b) (he : 0 < e) :
    ∀ᶠ n in atTop, profile τ (B n)-e ≤ scaledSquare (L n) (shellRadius (d n) (L n) (B n)) ∧
      widthSq (d n-1) (L n) (B n) ≤ profile τ (B n)+e := by
  let w := max 0 (profile τ b-e/2)
  have hw : 0 ≤ w := le_max_left ..
  have hw' : w < profile τ b := max_lt (profile_pos hτ hb) (by linarith)
  have hneg : profile τ b-e < w := (by linarith : profile τ b-e < profile τ b-e/2).trans_le (le_max_right ..)
  have hp := ((profile_continuous hτ) b hb).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hB,hnB⟩)
  have hl := SingleLower.bounded_lower d L B hτ hb hL hd hB hnB hw hw'
  have hu := width_bounded (fun n => d n-1) hL hτ (pred_dim d hτ hL hd).2 hb hB hnB
    (show profile τ b < profile τ b+e/2 by linarith)
  filter_upwards [dimension_large d hτ hL hd,hL.eventually_gt_atTop 0,hl,hu,
    hp.eventually_lt_const (show profile τ b < w+e by linarith),
    hp.eventually_const_lt (show profile τ b-e/2 < profile τ b by linarith)] with n hn hLn hl' hu' hp' hp''
  constructor
  · exact (by change profile τ (B n)<w+e at hp'; linarith : profile τ (B n)-e ≤ w).trans (scale_lower hn hLn hw hl')
  · change profile τ b - e/2 < profile τ (B n) at hp''
    linarith

/-- At diverging bias a fixed smaller sphere one dimension lower yields
the trusted asymptotic lower bound. -/
theorem along_infinity (d : ℕ → ℕ) {L B : ℕ → ℝ} {τ e : ℝ} (hτ : 0 < τ)
    (hL : Tendsto L atTop atTop) (hd : Tendsto (fun n => (d n:ℝ)/L n) atTop (𝓝 τ))
    (hB : Tendsto B atTop atTop) (he : 0 < e) :
    ∀ᶠ n in atTop, profile τ (B n)-e ≤ scaledSquare (L n) (shellRadius (d n) (L n) (B n)) ∧
      widthSq (d n-1) (L n) (B n) ≤ profile τ (B n)+e := by
  let q := trusted τ
  let w := max 0 (q-e/2)
  have hw : 0 ≤ w := le_max_left ..
  have hwq : w < q := max_lt (hτ.trans (trusted_gt hτ)) (by linarith)
  have hneg : q-e < w := (by linarith : q-e < q-e/2).trans_le (le_max_right ..)
  have hlim := profile_limit hτ
  obtain ⟨b,hb,hb0⟩ := ((hlim.eventually_const_lt hwq).and (eventually_ge_atTop (0:ℝ))).exists
  have hdim := pred_dim d hτ hL hd
  have hl := SingleLower.bounded_lower (fun n => d n-1) L (fun _ => b) hτ hb0 hL hdim.1 tendsto_const_nhds
    (Eventually.of_forall (fun _ => hb0)) hw hb
  have hu := width_unrestricted (fun n => d n-1) hL hτ hdim.2 (show q < q+e/2 by linarith)
  have hp := hlim.comp hB
  filter_upwards [dimension_large d hτ hL hd,hL.eventually_gt_atTop 0,hl,hu,hB.eventually_ge_atTop b,
    hp.eventually_lt_const (show q < w+e by linarith),hp.eventually_const_lt (show q-e/2 < q by linarith)]
    with n hn hLn hl' hu' hBn hp' hp''
  have hs : d n-1+1=d n := by omega
  have hemb := radius_embed_shell (d := d n-1) hLn hBn (ENNReal.ofReal (exp (-L n)))
  change shellRadius (d n-1) (L n) b ≤ shellRadius (d n-1+1) (L n) (B n) at hemb
  rw [hs] at hemb
  constructor
  · exact (by change profile τ (B n)<w+e at hp'; linarith : profile τ (B n)-e ≤ w).trans (scale_lower hn hLn hw (hl'.trans hemb))
  · change q-e/2 < profile τ (B n) at hp''
    linarith only [hu' (B n),hp'']

private theorem compact_or_infty (B : ℕ → ℝ) (hn : ∀ n, 0 ≤ B n) :
    Tendsto B atTop atTop ∨ ∃ b ≥ 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (B ∘ φ) atTop (𝓝 b) := by
  by_cases h : Tendsto B atTop atTop
  · exact Or.inl h
  · right
    rw [tendsto_atTop] at h
    push Not at h
    obtain ⟨c,hc⟩ := h
    have hs : ∃ᶠ n in atTop, B n ∈ Icc 0 c := hc.mono fun n hn' => ⟨hn n,hn'.le⟩
    obtain ⟨b,hb,φ,hφ,hB⟩ := isCompact_Icc.tendsto_subseq' hs
    exact ⟨b,hb.1,φ,hφ,hB⟩

/-- Uniform in *all* bias norms, including sequences diverging at any rate. -/
theorem uniform_bracket (d : ℕ → ℕ) {L : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hL : Tendsto L atTop atTop) (hd : Tendsto (fun n => (d n:ℝ)/L n) atTop (𝓝 τ))
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ B ≥ 0, profile τ B-e ≤ scaledSquare (L n) (shellRadius (d n) (L n) B) ∧
      widthSq (d n-1) (L n) B ≤ profile τ B+e := by
  by_contra hn
  change ¬ ∀ᶠ n in atTop, ∀ B ≥ 0, _ at hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose i hi B hB hf using hn
  have hi' : Tendsto i atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [eventually_ge_atTop x] with n hx using hx.trans (hi n)
  by_cases hI : Tendsto B atTop atTop
  · have hh := along_infinity (d ∘ i) (hL.comp hi') (hd.comp hi') hI he (hτ := hτ)
    obtain ⟨n,hn'⟩ := hh.exists
    exact (not_lt_of_ge hn'.2) (hf n hn'.1)
  · obtain ⟨b,hb,φ,hφ,hBn⟩ := (compact_or_infty B hB).resolve_left hI
    have hh := along_bounded (d ∘ i ∘ φ) ((hL.comp hi').comp hφ.tendsto_atTop)
      ((hd.comp hi').comp hφ.tendsto_atTop) hBn (Eventually.of_forall (fun n => hB (φ n))) hb he (hτ := hτ)
    obtain ⟨n,hn'⟩ := hh.exists
    exact (not_lt_of_ge hn'.2) (hf (φ n) hn'.1)

end
end ConfidenceBalls.SingleUpper
