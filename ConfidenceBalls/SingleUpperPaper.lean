module

public import ConfidenceBalls.SingleUpperUniform
public import ConfidenceBalls.SingleUpperScale

/-! Theorem 1 in the original variance units. Both minimax radii are
defined using all randomized reports and unrestricted coverage. -/

@[expose] public section

namespace ConfidenceBalls.SingleUpper

open MeasureTheory ProbabilityTheory Set Real Filter OneSource
open scoped ENNReal Topology

noncomputable section

/-- The submodel on which joint width is required. -/
inductive BiasClass
  | sphere
  | ball

def physicalRegion (d : ℕ) (s : BiasClass) (r : ℝ) : Set (Vec d × Vec d) :=
  match s with
  | .sphere => {p | ‖p.2‖=r}
  | .ball => {p | ‖p.2‖≤r}

def physicalRadius (d : ℕ) (N L : ℝ) (s : BiasClass) (r : ℝ) : ℝ≥0∞ :=
  Experiment.radius (lawSD (1/√N)) Prod.fst Set.univ (physicalRegion d s r)
    (ENNReal.ofReal (exp (-L)))

def magnitude (s : BiasClass) (B : ℝ) : Set ℝ :=
  match s with
  | .sphere => {B}
  | .ball => Iic B

def unitRadius (d : ℕ) (L : ℝ) (s : BiasClass) (B : ℝ) : ℝ≥0∞ :=
  match s with
  | .sphere => shellRadius d L B
  | .ball => nestedRadius d L B

theorem physical_region_scaled (d : ℕ) {N L : ℝ} (hN : 0 < N) (hL : 0 < L)
    (s : BiasClass) {r : ℝ} (hr : 0 ≤ r) :
    physicalRegion d s r = biasRegion d N L (magnitude s (N*r^2/L)) := by
  have hm : StrictMonoOn (fun x : ℝ => N*x^2/L) (Ici 0) := by
    intro x hx y hy hxy
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ((sq_lt_sq₀ hx hy).2 hxy) hN) hL
  ext p
  cases s with
  | sphere => exact (hm.eq_iff_eq (norm_nonneg p.2) hr).symm
  | ball => exact (hm.le_iff_le (norm_nonneg p.2) hr).symm

theorem unitRadius_region (d : ℕ) (L : ℝ) (s : BiasClass) (B : ℝ) :
    Experiment.radius (fun p : Vec d × Vec d => law p.1 p.2) Prod.fst Set.univ
      (biasRegion d 1 L (magnitude s B)) (ENNReal.ofReal (exp (-L))) = unitRadius d L s B := by
  cases s <;> simp [unitRadius,shellRadius,nestedRadius,biasRegion,magnitude]

theorem normalization {d : ℕ} {N L : ℝ} (hN : 0 < N) (hL : 0 < L) (s : BiasClass) {r : ℝ}
    (hr : 0 ≤ r) :
    N*(physicalRadius d N L s r).toReal^2/L = scaledSquare L (unitRadius d L s (N*r^2/L)) := by
  rw [physicalRadius,physical_region_scaled d hN hL s hr,radius_precision d hN,unitRadius_region,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),mul_pow,← mul_assoc,div_pow,sq_sqrt hN.le]
  simp [scaledSquare,hN.ne']

/-- The supremum over all physical radii, with the original N/L scaling. -/
def worstError (d : ℕ) (N L τ : ℝ) (s : BiasClass) : ℝ :=
  sSup ((fun r => |N*(physicalRadius d N L s r).toReal^2/L-profile τ (N*r^2/L)|) '' Ici 0)

theorem worstError_limit (d : ℕ → ℕ) {N L : ℕ → ℝ} {τ : ℝ} (hN : ∀ i, 0 < N i)
    (hτ : 0 < τ) (hL : Tendsto L atTop atTop) (hd : Tendsto (fun i => (d i:ℝ)/L i) atTop (𝓝 τ))
    (s : BiasClass) : Tendsto (fun i => worstError (d i) (N i) (L i) τ s) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    apply Eventually.of_forall
    intro i
    exact ha.trans_le (Real.sSup_nonneg (by rintro _ ⟨r,_,rfl⟩; exact abs_nonneg _))
  · intro e he
    have he' : 0 < e/2 := by linarith
    filter_upwards [uniform_bracket d hτ hL hd he', dimension_large d hτ hL hd,hL.eventually_gt_atTop 0]
      with i hi hdim hLi
    apply lt_of_le_of_lt (b := e/2) _ (by linarith)
    refine Real.sSup_le ?_ he'.le
    rintro _ ⟨r,hr,rfl⟩
    dsimp only
    rw [normalization (hN i) hLi s hr]
    let B := N i*r^2/L i
    obtain ⟨hl,hu⟩ := hi B (by dsimp [B]; positivity [hN i])
    obtain ⟨_,hs,hn⟩ := sandwich hdim hLi B
    change |scaledSquare (L i) (unitRadius (d i) (L i) s B)-profile τ B| ≤ e/2
    cases s <;> dsimp only [unitRadius] <;> apply abs_le.mpr <;> constructor <;> linarith

theorem scaled_valid {d : ℕ} {N L : ℝ} (hN : 0 < N) (S : Set ℝ)
    (κ : Experiment.Rule (Vec d × Vec d) (Vec d)) {r δ : ℝ≥0∞}
    (hval : Experiment.valid (fun p : Vec d × Vec d => law p.1 p.2) Prod.fst κ (biasRegion d 1 L S) r δ) :
    Experiment.valid (lawSD (1/√N)) Prod.fst (dilateRule (1/√N) κ) (biasRegion d N L S)
      (ENNReal.ofReal (1/√N)*r) δ := by
  have hc : 0 < 1/√N := by positivity
  have he : N*(1/√N)^2=1 := by rw [div_pow,sq_sqrt hN.le]; field_simp
  rw [← show (lawSD 1 : Vec d × Vec d → Measure (Vec d × Vec d)) = (fun p => law p.1 p.2) from funext lawSD_one] at hval
  simpa only [mul_one,image_biasRegion _ hc he] using valid_dilate hc hval

def physicalCap (N L v : ℝ) := ENNReal.ofReal √(L*v/N)

theorem cap_scale {N : ℝ} (hN : 0 < N) (L v : ℝ) :
    ENNReal.ofReal (1/√N)*ENNReal.ofReal √(L*v) = physicalCap N L v := by
  rw [← ENNReal.ofReal_mul (by positivity),physicalCap,sqrt_div' _ hN.le]
  congr 1
  ring

/-- A reporting kernel given by a single measurable center and radius. -/
def MeasurableBall {d : ℕ} (κ : Experiment.Rule (Vec d × Vec d) (Vec d)) : Prop :=
  ∃ (f : Vec d × Vec d → Vec d × ℝ≥0∞) (hf : Measurable f), κ = Kernel.deterministic f hf

theorem dilate_rule_measurable (k : ℕ) [NeZero k] {L : ℝ} (hL : 0 < L) (c : ℝ) :
    MeasurableBall (dilateRule c (rule k hL)) := by
  rw [dilateRule,rule,← Kernel.deterministic_comp_eq_map (measurable_dilateReport _ _),
    ← Kernel.comp_deterministic_eq_comap,Kernel.deterministic_comp_deterministic,
    Kernel.deterministic_comp_deterministic]
  exact ⟨_,_,rfl⟩

private theorem finite_common (d : ℕ) {N L : ℝ} (hN : 0 < N) (hd : 2 ≤ d) (hL : 0 < L) :
    ∃ κ : Experiment.Rule (Vec d × Vec d) (Vec d), MeasurableBall κ ∧ IsMarkovKernel κ ∧
      Experiment.valid (lawSD (1/√N)) Prod.fst κ Set.univ ⊤ (ENNReal.ofReal (exp (-L))) ∧
      ∀ r ≥ 0, Experiment.valid (lawSD (1/√N)) Prod.fst κ (physicalRegion d .ball r)
        (physicalCap N L (widthSq (d-1) L (N*r^2/L))) (ENNReal.ofReal (exp (-L))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm 2 k]
  let κ := rule (k+1) hL
  have hc : 0 < 1/√N := by positivity
  refine ⟨dilateRule (1/√N) κ,dilate_rule_measurable _ hL _,inferInstance,?_,?_⟩
  · have h := honest (k := k+1) hL
    have h' : Experiment.valid (fun p : Vec (k+2) × Vec (k+2) => law p.1 p.2) Prod.fst κ
        (biasRegion (k+2) 1 L Set.univ) ⊤ (ENNReal.ofReal (exp (-L))) := h
    simpa only [biasRegion,Set.mem_univ,Set.ofPred_true,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc)] using
      scaled_valid hN Set.univ κ h'
  · intro r hr
    let B := N*r^2/L
    have h := valid_ball (k := k+1) hL B
    have h' : Experiment.valid (fun p : Vec (k+2) × Vec (k+2) => law p.1 p.2) Prod.fst κ
        (biasRegion (k+2) 1 L (Iic B)) (ENNReal.ofReal √(L*widthSq (k+1) L B)) (ENNReal.ofReal (exp (-L))) := by
      simpa only [biasRegion,one_mul,Set.mem_Iic] using h
    have hs := scaled_valid hN (Iic B) κ h'
    rw [cap_scale hN] at hs
    rw [physical_region_scaled _ hN hL .ball hr]
    exact hs

private theorem full_common (d : ℕ) (N L : ℝ) :
    ∃ κ : Experiment.Rule (Vec d × Vec d) (Vec d), MeasurableBall κ ∧ IsMarkovKernel κ ∧
      Experiment.valid (lawSD (1/√N)) Prod.fst κ Set.univ ⊤ (ENNReal.ofReal (exp (-L))) := by
  let f (_ : Vec d × Vec d) : Vec d × ℝ≥0∞ := (0,⊤)
  refine ⟨Kernel.deterministic f measurable_const,⟨f,measurable_const,rfl⟩,inferInstance,?_⟩
  intro p _
  rw [Measure.deterministic_comp_eq_map,Measure.map_apply measurable_const (Experiment.measurable_failure _ _)]
  simp [Experiment.failure]

/-- Every sample size has an honest reporting rule. Its choice is independent
of both the bias class and its radius, and independent of the tolerance. -/
def CommonAttainment (d : ℕ → ℕ) (N L : ℕ → ℝ) (τ : ℝ) : Prop :=
  ∃ κ : ∀ i, Experiment.Rule (Vec (d i) × Vec (d i)) (Vec (d i)),
    (∀ i, MeasurableBall (κ i) ∧ IsMarkovKernel (κ i) ∧ Experiment.valid (lawSD (1/√(N i))) Prod.fst (κ i) Set.univ ⊤
      (ENNReal.ofReal (exp (-L i)))) ∧
    ∀ e > 0, ∀ᶠ i in atTop, ∀ r ≥ 0, ∀ s : BiasClass,
      Experiment.valid (lawSD (1/√(N i))) Prod.fst (κ i) (physicalRegion (d i) s r)
        (physicalCap (N i) (L i) (profile τ (N i*r^2/L i)+e)) (ENNReal.ofReal (exp (-L i)))

theorem common_attainment (d : ℕ → ℕ) {N L : ℕ → ℝ} {τ : ℝ} (hN : ∀ i, 0 < N i)
    (hτ : 0 < τ) (hL : Tendsto L atTop atTop) (hd : Tendsto (fun i => (d i:ℝ)/L i) atTop (𝓝 τ)) :
    CommonAttainment d N L τ := by
  classical
  have hs (i : ℕ) : ∃ κ : Experiment.Rule (Vec (d i) × Vec (d i)) (Vec (d i)), MeasurableBall κ ∧ IsMarkovKernel κ ∧
      Experiment.valid (lawSD (1/√(N i))) Prod.fst κ Set.univ ⊤ (ENNReal.ofReal (exp (-L i))) ∧
      (2 ≤ d i → 0 < L i → ∀ r ≥ 0, Experiment.valid (lawSD (1/√(N i))) Prod.fst κ (physicalRegion (d i) .ball r)
        (physicalCap (N i) (L i) (widthSq (d i-1) (L i) (N i*r^2/L i))) (ENNReal.ofReal (exp (-L i)))) := by
    by_cases h : 2 ≤ d i ∧ 0 < L i
    · obtain ⟨κ,hdet,hm,hc,hw⟩ := finite_common (d i) (hN i) h.1 h.2
      exact ⟨κ,hdet,hm,hc,fun _ _ => hw⟩
    · obtain ⟨κ,hdet,hm,hc⟩ := full_common (d i) (N i) (L i)
      exact ⟨κ,hdet,hm,hc,fun h1 h2 => False.elim (h ⟨h1,h2⟩)⟩
  choose κ hdet hm hc hw using hs
  refine ⟨κ,fun i => ⟨hdet i,hm i,hc i⟩,?_⟩
  intro e he
  filter_upwards [dimension_large d hτ hL hd,hL.eventually_gt_atTop 0,uniform_bracket d hτ hL hd he]
    with i hi hLi hb
  intro r hr s
  apply Experiment.valid_mono (hw i hi hLi r hr)
  · cases s with
    | sphere => exact fun _ hp => le_of_eq hp
    | ball => exact Subset.rfl
  · apply ENNReal.ofReal_le_ofReal
    apply sqrt_le_sqrt
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hb _ (by positivity [hN i])).2 hLi.le) (hN i).le

theorem physical_finite {d : ℕ} {N L : ℝ} (hd : 2 ≤ d) (hN : 0 < N) (hL : 0 < L)
    (s : BiasClass) {r : ℝ} (hr : 0 ≤ r) : physicalRadius d N L s r ≠ ⊤ := by
  rw [physicalRadius,physical_region_scaled d hN hL s hr,radius_precision d hN,unitRadius_region]
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  have hn := (sandwich hd hL (N*r^2/L)).1
  cases s with
  | sphere => exact ne_top_of_le_ne_top hn (shell_le_nested ..)
  | ball => exact hn

/-- Manuscript Theorem 1. In two independent isotropic Gaussian observations
with variance 1/N, the supremum is over every physical bias length r≥0.
The two uniform limits and the common rule share the same explicit profile. -/
theorem paper_single (d : ℕ → ℕ) {N L : ℕ → ℝ} {τ : ℝ} (hN : ∀ i, 0 < N i)
    (hτ : 0 < τ) (hL : Tendsto L atTop atTop) (hd : Tendsto (fun i => (d i:ℝ)/L i) atTop (𝓝 τ)) :
    Tendsto (fun i => worstError (d i) (N i) (L i) τ .sphere) atTop (𝓝 0) ∧
    Tendsto (fun i => worstError (d i) (N i) (L i) τ .ball) atTop (𝓝 0) ∧
    CommonAttainment d N L τ ∧ ContinuousOn (profile τ) (Ici 0) ∧
    StrictMonoOn (profile τ) (Ici 0) ∧ trusted τ/2 < profile τ 0 ∧ profile τ 0 < trusted τ ∧
    Tendsto (profile τ) atTop (𝓝 (trusted τ)) := by
  refine ⟨worstError_limit d hN hτ hL hd .sphere,worstError_limit d hN hτ hL hd .ball,
    common_attainment d hN hτ hL hd,profile_continuous hτ,profile_strictMono hτ,zero_bias_gap hτ,
    ?_,profile_limit hτ⟩
  apply fiber_lt_trusted hτ
  have h := Radial.upper_gt_mean hτ (k := 0/2) (by norm_num) zero_lt_one
  linarith

end
end ConfidenceBalls.SingleUpper
