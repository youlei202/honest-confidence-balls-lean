module

public import ConfidenceBalls.ContactGamma
public import ConfidenceBalls.ContactExample
public import ConfidenceBalls.ContactPeakUpper
public import ConfidenceBalls.ContactThresholds
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Tactic

/-!
# Testing a reliability label at a contact of diagnostic rate sublevels

The statistic is the unnormalized scalar score, e.g. `L * tr (A * H)`.
The half-line calculations use the exponentially tilted measure in mathlib.
The two probability laws may be different, and the competing law can be indexed
by any nuisance parameter. Neither the cut nor the nominal law is changed as
the competing parameter varies.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory Topology

namespace ConfidenceBalls.Contact

/-- Undo an exponential tilt on an arbitrary measurable event of the score. -/
theorem inverseTilt (μ : Measure ℝ) (s : Set ℝ) (hs : MeasurableSet s) (t ψ : ℝ)
    (hmgf : ∫ x, exp (t * x) ∂μ = exp ψ) :
    μ s = ∫⁻ x in s, ENNReal.ofReal (exp (ψ - t * x)) ∂(μ.tilted (fun y ↦ t * y)) := by
  rw [setLIntegral_tilted' _ _ hs, hmgf]
  have cancel (x : ℝ) :
      ENNReal.ofReal (exp (t * x) / exp ψ) * ENNReal.ofReal (exp (ψ - t * x)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← exp_sub, ← exp_add]
    simp
  simp_rw [cancel, setLIntegral_one]

/-- A pointwise upper bound on the tilted density gives domination of measures. -/
theorem densityDomination {ν : Measure ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hν : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf : ∀ᵐ x ∂volume, f x ≤ M) : ν ≤ ENNReal.ofReal M • volume := by
  rw [hν, ← withDensity_const]
  exact withDensity_mono (hf.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)

/-- Adding independent noise preserves a Lebesgue density bound, uniformly in its law. -/
theorem convolutionDomination (noise kernel : Measure ℝ) [IsProbabilityMeasure noise]
    [SFinite kernel] {C : ℝ≥0∞} (hcap : kernel ≤ C • volume) :
    noise ∗ kernel ≤ C • volume := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.conv, Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (by exact (by fun_prop : Measurable (fun z : ℝ × ℝ ↦ z.1 + z.2)) hs)]
  have shifted (x : ℝ) : kernel ((fun y : ℝ ↦ x + y) ⁻¹' s) ≤ C * volume s := by
    specialize hcap ((fun y : ℝ ↦ x + y) ⁻¹' s)
    have inv : volume ((fun y : ℝ ↦ x + y) ⁻¹' s) = volume s := by
      rw [← Measure.map_apply (μ := volume) (measurable_const_add x) hs,
        Measure.IsAddLeftInvariant.map_add_left_eq_self]
    simpa [smul_eq_mul, inv] using hcap
  calc
    _ ≤ ∫⁻ _ : ℝ, C * volume s ∂noise := lintegral_mono shifted
    _ = _ := by simp [smul_eq_mul]

/-- The nonzero tilted eigenvalue can have either sign. An independent remainder
can carry the entire nuisance mean. No moment or density is needed for it. -/
theorem signedChiSquareSumDomination {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {noise kernel : X → ℝ} (hn : Measurable noise) (hk : Measurable kernel)
    (hi : IndepFun noise kernel μ) {d : ℕ} {rate c L : ℝ} (hr : 0 < rate) (hc : 0 < c)
    (hL : 0 < L) (hd : c * L ≤ ((d : ℝ)-3)/2)
    (hkernel : μ.map kernel = gammaMeasure (((d : ℝ)-1)/2) rate ∨
      μ.map kernel = (gammaMeasure (((d : ℝ)-1)/2) rate).map Neg.neg) :
    μ.map (noise + kernel) ≤ ENNReal.ofReal ((rate * exp 1 / √c) / √L) • volume := by
  rw [hi.map_add_eq_map_conv_map hn hk]
  apply convolutionDomination
  rcases hkernel with h | h
  · rw [h]; exact chiSquareDomination hr hc hL hd
  · rw [h]; exact reflectedDomination (chiSquareDomination hr hc hL hd)

/-- Compare the original event probability to a Lebesgue integral of the inverse tilt. -/
theorem inverseTilt_le_integral (μ : Measure ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (t ψ M : ℝ) (hmgf : ∫ x, exp (t * x) ∂μ = exp ψ)
    (hcap : μ.tilted (fun y ↦ t * y) ≤ ENNReal.ofReal M • volume) :
    μ s ≤ ENNReal.ofReal M * ∫⁻ x in s, ENNReal.ofReal (exp (ψ - t * x)) := by
  rw [inverseTilt μ s hs t ψ hmgf]
  calc
    _ ≤ ∫⁻ x in s, ENNReal.ofReal (exp (ψ - t * x)) ∂(ENNReal.ofReal M • volume) :=
      lintegral_mono' (Measure.restrict_mono (by rfl) hcap) le_rfl
    _ = _ := by rw [Measure.restrict_smul, lintegral_smul_measure]; rfl

/-- A positive tilt controls rejection on the open upper half-line. -/
theorem upperTail (μ : Measure ℝ) {a h ψ M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (hmgf : ∫ x, exp (h * x) ∂μ = exp ψ)
    (hcap : μ.tilted (fun y ↦ h * y) ≤ ENNReal.ofReal M • volume) :
    μ.real (Ioi a) ≤ M * exp (ψ - h * a) / h := by
  have hn : -h < 0 := neg_neg_of_pos hh
  have eqn (x : ℝ) : exp (ψ - h * x) = exp ψ * exp (-h * x) := by
    rw [← exp_add]; congr 1; ring
  have hI : IntegrableOn (fun x ↦ exp (ψ - h * x)) (Ioi a) := by
    simp_rw [eqn]
    exact (integrableOn_exp_mul_Ioi hn a).const_mul _
  have bound := inverseTilt_le_integral μ (Ioi a) measurableSet_Ioi h ψ M hmgf hcap
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ (exp_pos _).le)] at bound
  simp_rw [eqn] at bound
  rw [integral_const_mul, integral_exp_mul_Ioi hn, neg_div_neg_eq,
    ← ENNReal.ofReal_mul hM] at bound
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [eqn]
  convert bound using 2; ring

/-- A negative tilt controls false selection on the closed lower half-line, including ties. -/
theorem lowerTail (μ : Measure ℝ) {a h ψ M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (hmgf : ∫ x, exp ((-h) * x) ∂μ = exp ψ)
    (hcap : μ.tilted (fun y ↦ (-h) * y) ≤ ENNReal.ofReal M • volume) :
    μ.real (Iic a) ≤ M * exp (ψ + h * a) / h := by
  have eqn (x : ℝ) : exp (ψ - -h * x) = exp ψ * exp (h * x) := by
    rw [← exp_add]; congr 1; ring
  have hI : IntegrableOn (fun x ↦ exp (ψ - -h * x)) (Iic a) := by
    simp_rw [eqn]
    exact (integrableOn_exp_mul_Iic hh a).const_mul _
  have bound := inverseTilt_le_integral μ (Iic a) measurableSet_Iic (-h) ψ M hmgf hcap
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ (exp_pos _).le)] at bound
  simp_rw [eqn] at bound
  rw [integral_const_mul, integral_exp_mul_Iic hh, ← ENNReal.ofReal_mul hM] at bound
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [exp_add]
  convert bound using 2; ring

/-- Nominal rejection and false selection on every competing nuisance law at one cut.
At the exact contact the two defects can be taken zero in the ideal calibration.
Bounded cumulant perturbations enter as multiplicative exponentials. -/
theorem twoContactErrors {ι : Type*} (nom : Measure ℝ) (comp : ι → Measure ℝ)
    {a L t h C D ψ u v : ℝ} {κ : ι → ℝ} (hL : 0 < L) (hh : 0 < h) (ht : 0 < t)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (mgfN : ∫ x, exp (h * x) ∂nom = exp ψ)
    (mgfC : ∀ b, ∫ x, exp (-t * x) ∂(comp b) = exp (κ b))
    (capN : nom.tilted (fun x ↦ h * x) ≤ ENNReal.ofReal (C / √L) • volume)
    (capC : ∀ b, (comp b).tilted (fun x ↦ -t * x) ≤ ENNReal.ofReal (D / √L) • volume)
    (costN : ψ - h * a ≤ -L + u) (costC : ∀ b, κ b + t * a ≤ -L + v) :
    nom.real (Ioi a) ≤ (C / h) * exp u / √L * exp (-L) ∧
    ∀ b, (comp b).real (Iic a) ≤ (D / t) * exp v / √L * exp (-L) := by
  constructor
  · calc
      _ ≤ C / √L * exp (ψ - h * a) / h := upperTail nom hh (by positivity) mgfN capN
      _ ≤ C / √L * exp (-L + u) / h :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr costN) (by positivity)) hh.le
      _ = _ := by rw [exp_add]; ring
  · intro b
    calc
      _ ≤ D / √L * exp (κ b + t * a) / t :=
        lowerTail (comp b) ht (by positivity) (mgfC b) (capC b)
      _ ≤ D / √L * exp (-L + v) / t :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (costC b)) (by positivity)) ht.le
      _ = _ := by rw [exp_add]; ring

/-- Moving the cut by this amount spends a fixed share of the competing error.
The positive tilt benefits from the same shift. The shift is on the raw score. -/
theorem logarithmicCutShift {L r t : ℝ} (hL : 0 < L) (hr : 0 < r) (ht : 0 < t)
    (h : ℝ) :
    let shift := (log (√L) + log r) / t
    exp (t * shift) / √L = r ∧
    exp (-h * shift) / √L = exp (-(1 + h / t) * (log L / 2) - h / t * log r) := by
  dsimp
  have hs : 0 < √L := sqrt_pos.2 hL
  constructor
  · rw [mul_div_cancel₀ _ ht.ne', exp_add, exp_log hs, exp_log hr]
    field_simp
  · rw [← exp_log hs, ← exp_sub, exp_log hs, log_sqrt hL.le]
    congr 1
    ring

/-- The calibrated raw-score threshold leaves the competing error at a chosen
fixed share. Its effect on nominal rejection is the full `(1+h/t) log L / 2`
gain, even when the nominal cumulant has a positive defect. -/
theorem calibratedContactErrors {ι : Type*} (nom : Measure ℝ) (comp : ι → Measure ℝ)
    {a L t h C D ψ u v r : ℝ} {κ : ι → ℝ} (hL : 0 < L) (hh : 0 < h) (ht : 0 < t)
    (hr : 0 < r) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (mgfN : ∫ x, exp (h * x) ∂nom = exp ψ)
    (mgfC : ∀ b, ∫ x, exp (-t * x) ∂(comp b) = exp (κ b))
    (capN : nom.tilted (fun x ↦ h*x) ≤ ENNReal.ofReal (C / √L) • volume)
    (capC : ∀ b, (comp b).tilted (fun x ↦ -t*x) ≤ ENNReal.ofReal (D / √L) • volume)
    (costN : ψ-h*a ≤ -L+u) (costC : ∀ b, κ b+t*a ≤ -L+v) :
    let shift := (log (√L) + log r) / t
    nom.real (Ioi (a+shift)) ≤ (C/h) * exp u *
      exp (-(1+h/t)*(log L/2) - h/t*log r) * exp (-L) ∧
    ∀ b, (comp b).real (Iic (a+shift)) ≤ (D/t) * exp v * r * exp (-L) := by
  let s := (log (√L) + log r)/t
  have hn : ψ-h*(a+s) ≤ -L+(u-h*s) := by nlinarith
  have hc (b : ι) : κ b+t*(a+s) ≤ -L+(v+t*s) := by nlinarith [costC b]
  have errors := twoContactErrors nom comp hL hh ht hC hD mgfN mgfC capN capC hn hc
  have shift := logarithmicCutShift hL hr ht h
  change exp (t*s)/√L = r ∧ exp (-h*s)/√L = _ at shift
  dsimp only
  constructor
  · apply errors.1.trans_eq
    rw [← shift.2, show exp (u-h*s) = exp u * exp (-h*s) by rw [← exp_add]; congr 1; ring]
    ring
  · intro b
    apply (errors.2 b).trans_eq
    rw [exp_add]
    calc
      _ = (D/t)*exp v*(exp (t*s)/√L)*exp (-L) := by ring
      _ = _ := by rw [shift.1]

/-- A cumulant defect strictly below the half-log window makes the probability
negligible relative to the original confidence budget. -/
theorem vanishingWindow (L defect : ℕ → ℝ) (C : ℝ) (hL : ∀ n, 0 < L n)
    (hwindow : Tendsto (fun n ↦ defect n - log (L n) / 2) atTop atBot) :
    Tendsto (fun n ↦ C * exp (defect n) / √(L n)) atTop (𝓝 0) := by
  have h := (tendsto_exp_atBot.comp hwindow).const_mul C
  simp only [mul_zero] at h
  convert h using 1
  funext n
  change _ = C * exp (defect n - log (L n) / 2)
  rw [← log_sqrt (hL n).le, exp_sub, exp_log (sqrt_pos.2 (hL n))]
  ring

/-- Two full-dimensional convex diagnostic regions with disjoint interiors and
a shared point have a nonzero cut through that point. On either interior the
classification is strict, and each entire region lies in its closed half-space. -/
theorem existsContactCut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A J : Set E} {x₀ : E} (hA : Convex ℝ A) (hJ : Convex ℝ J)
    (nA : (interior A).Nonempty) (nJ : (interior J).Nonempty)
    (disj : Disjoint (interior A) (interior J)) (inA : x₀ ∈ A) (inJ : x₀ ∈ J) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧ (∀ x ∈ A, ℓ x ≤ ℓ x₀) ∧ (∀ x ∈ J, ℓ x₀ ≤ ℓ x) ∧
      (∀ x ∈ interior A, ℓ x < ℓ x₀) ∧ (∀ x ∈ interior J, ℓ x₀ < ℓ x) := by
  obtain ⟨f,u,a,j⟩ := geometric_hahn_banach_open_open hA.interior isOpen_interior
    hJ.interior isOpen_interior disj
  have closedA : A ⊆ f ⁻¹' Iic u := by
    have incl : interior A ⊆ f ⁻¹' Iic u := fun x hx ↦ (a x hx).le
    have hs := closure_minimal incl (isClosed_Iic.preimage f.continuous)
    rw [hA.closure_interior_eq_closure_of_nonempty_interior nA] at hs
    exact subset_trans subset_closure hs
  have closedJ : J ⊆ f ⁻¹' Ici u := by
    have incl : interior J ⊆ f ⁻¹' Ici u := fun x hx ↦ (j x hx).le
    have hs := closure_minimal incl (isClosed_Ici.preimage f.continuous)
    rw [hJ.closure_interior_eq_closure_of_nonempty_interior nJ] at hs
    exact subset_trans subset_closure hs
  have eqn : f x₀ = u := le_antisymm (closedA inA) (closedJ inJ)
  have nonzero : f ≠ 0 := by
    obtain ⟨a₀,ha₀⟩ := nA
    obtain ⟨j₀,hj₀⟩ := nJ
    intro hz
    simpa [hz] using (a a₀ ha₀).trans (j j₀ hj₀)
  exact ⟨f,nonzero, fun _ hx ↦ eqn ▸ closedA hx, fun _ hx ↦ eqn ▸ closedJ hx,
    fun x hx ↦ eqn ▸ a x hx, fun x hx ↦ eqn ▸ j x hx⟩

section Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- First-order data at contact. Costs need only have the stated support on the
given diagnostic domain, so a positive-definite matrix cone can be used directly. -/
structure SupportingContact (domain : Set E) (nom : E × ℝ → ℝ) (comp : E → ℝ) where
  point : E
  point_mem : point ∈ domain
  bias : ℝ
  bias_pos : 0 < bias
  score : E →ₗ[ℝ] ℝ
  ratio : ℝ
  ratio_pos : 0 < ratio
  slope : ℝ
  slope_pos : 0 < slope
  nominal_eq : nom (point, bias) = 1
  competing_eq : comp point = 1
  nominal_support : ∀ x ∈ domain, ∀ b : ℝ, 0 ≤ b →
    1 + (score x - score point) + slope * (b - bias) ≤ nom (x, b)
  competing_support : ∀ x ∈ domain, 1 - ratio * (score x - score point) ≤ comp x

namespace SupportingContact

variable {Ω : Set E} {nom : E × ℝ → ℝ} {comp : E → ℝ} (c : SupportingContact Ω nom comp)

/-- The weighted sum cancels the opposing normals. In particular every diagnostic
pays a strictly positive excess over unit cost above the contact. -/
theorem gap {x : E} (hx : x ∈ Ω) {b : ℝ} (hb : 0 ≤ b) :
    1 + (c.ratio / (1 + c.ratio)) * c.slope * (b - c.bias) ≤ max (nom (x,b)) (comp x) := by
  have n := (c.nominal_support x hx b hb).trans (le_max_left (nom (x,b)) (comp x))
  have j := (c.competing_support x hx).trans (le_max_right (nom (x,b)) (comp x))
  have hp := c.ratio_pos
  field_simp [show 0 < 1 + c.ratio by linarith]
  nlinarith [mul_le_mul_of_nonneg_left n hp.le]

/-- At contact, the common closed sublevel lies on the separating hyperplane.
Both costs there are exactly one. -/
theorem equalitiesAtContact {x : E} (hx : x ∈ Ω) (hn : nom (x,c.bias) ≤ 1) (hj : comp x ≤ 1) :
    c.score x = c.score c.point ∧ nom (x,c.bias) = 1 ∧ comp x = 1 := by
  have n := c.nominal_support x hx c.bias c.bias_pos.le
  have j := c.competing_support x hx
  have hscore : c.score x = c.score c.point := by
    apply le_antisymm
    · linarith
    · by_contra! h
      have := mul_neg_of_pos_of_neg c.ratio_pos (sub_neg.2 h)
      linarith
  rw [hscore] at n j
  exact ⟨hscore, by linarith, by linarith⟩

/-- No common closed diagnostic remains above contact. -/
theorem disjointAbove {b : ℝ} (hb : c.bias < b) :
    Disjoint {x ∈ Ω | nom (x,b) ≤ 1} {x ∈ Ω | comp x ≤ 1} := by
  rw [Set.disjoint_left]
  intro x hn hj
  have h := (c.gap hn.1 (c.bias_pos.trans hb).le).trans (max_le hn.2 hj.2)
  have hp := c.ratio_pos
  have hs := c.slope_pos
  have : 0 < c.ratio / (1 + c.ratio) * c.slope * (b - c.bias) := by positivity
  linarith

/-- Strict nominal convexity rules out two distinct contact diagnostics. -/
theorem uniqueAtContact (hnc : StrictConvexOn ℝ Ω (fun x ↦ nom (x,c.bias)))
    (hjc : ConvexOn ℝ Ω comp) {x : E} (hx : x ∈ Ω)
    (hn : nom (x,c.bias) ≤ 1) (hj : comp x ≤ 1) : x = c.point := by
  by_contra hne
  let m := (1/2 : ℝ) • x + (1/2 : ℝ) • c.point
  have half : (0 : ℝ) < 1/2 := by norm_num
  have one : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have hm : m ∈ Ω := hjc.1 hx c.point_mem half.le half.le one
  have hmN : nom (m,c.bias) < 1 :=
    (hnc.lt_on_open_segment' hx c.point_mem hne half half one).trans_le (max_le hn c.nominal_eq.le)
  have hmJ := hjc.2 hx c.point_mem half.le half.le one
  change comp m ≤ (1/2 : ℝ) * comp x + 1/2 * comp c.point at hmJ
  have hmJ' : comp m ≤ 1 := by linarith [c.competing_eq]
  exact (ne_of_lt hmN) (c.equalitiesAtContact hm hmN.le hmJ').2.1

/-- Mixing a strictly feasible central model with the contact gives a strict
overlap at every smaller nonnegative squared bias. -/
theorem overlapBelow (hnc : ConvexOn ℝ (Ω ×ˢ Ici 0) nom) (hjc : ConvexOn ℝ Ω comp)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) (hn₀ : nom (x₀,0) < 1) (hj₀ : comp x₀ < 1)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b < c.bias) :
    ∃ x ∈ Ω, nom (x,b) < 1 ∧ comp x < 1 := by
  let u := b / c.bias
  have h0 : 0 ≤ u := div_nonneg hb c.bias_pos.le
  have h1 : u < 1 := (div_lt_one c.bias_pos).2 hb'
  have ha : 0 < 1-u := sub_pos.2 h1
  have hab : (1-u)+u = 1 := by ring
  let x := (1-u) • x₀ + u • c.point
  have hx : x ∈ Ω := hjc.1 hx₀ c.point_mem ha.le h0 hab
  have hn := hnc.2 (show (x₀,(0:ℝ)) ∈ Ω ×ˢ Ici 0 from ⟨hx₀,by simp⟩)
    (show (c.point,c.bias) ∈ Ω ×ˢ Ici 0 from ⟨c.point_mem,c.bias_pos.le⟩) ha.le h0 hab
  have he : u * c.bias = b := div_mul_cancel₀ b c.bias_pos.ne'
  change nom (x, (1-u)*0 + u*c.bias) ≤ (1-u)*nom (x₀,0) + u*nom (c.point,c.bias) at hn
  rw [mul_zero, zero_add, he, c.nominal_eq] at hn
  have hj := hjc.2 hx₀ c.point_mem ha.le h0 hab
  change comp x ≤ (1-u)*comp x₀ + u*comp c.point at hj
  rw [c.competing_eq] at hj
  exact ⟨x, hx, by nlinarith [mul_lt_mul_of_pos_left hn₀ ha],
    by nlinarith [mul_lt_mul_of_pos_left hj₀ ha]⟩

/-- A scalar-direction Fenchel conjugate, restricted to attainable diagnostics. -/
noncomputable def diagnosticConjugate (Ω : Set E) (direction cost : E → ℝ) : ℝ :=
  sSup ((fun x ↦ direction x - cost x) '' Ω)

/-- The nominal cumulant decreases at least at the certified slope above contact. -/
theorem nominalConjugate_le {b : ℝ} (hb : 0 ≤ b) :
    diagnosticConjugate Ω c.score (fun x ↦ nom (x,b)) ≤
      c.score c.point - 1 - c.slope * (b-c.bias) := by
  apply csSup_le ((Set.nonempty_of_mem c.point_mem).image _)
  rintro _ ⟨x,hx,rfl⟩
  linarith [c.nominal_support x hx b hb]

/-- At the contact, the nominal support attains its conjugate. -/
theorem nominalConjugate_eq :
    diagnosticConjugate Ω c.score (fun x ↦ nom (x,c.bias)) = c.score c.point - 1 := by
  apply le_antisymm
  · simpa using c.nominalConjugate_le c.bias_pos.le
  · have hb : BddAbove ((fun x ↦ c.score x - nom (x,c.bias)) '' Ω) := by
      refine ⟨c.score c.point-1, ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      linarith [c.nominal_support x hx c.bias c.bias_pos.le]
    have h := le_csSup hb (mem_image_of_mem (fun x ↦ c.score x - nom (x,c.bias)) c.point_mem)
    simpa [diagnosticConjugate, c.nominal_eq] using h

/-- On every competing nuisance law its fixed-parameter rate dominates the face
rate. Thus the same negative tilt controls its cumulant at every nuisance value. -/
theorem competingConjugate_le (joint : E → ℝ) (hjoint : ∀ x ∈ Ω, comp x ≤ joint x) :
    diagnosticConjugate Ω (fun x ↦ -c.ratio * c.score x) joint ≤
      -c.ratio * c.score c.point - 1 := by
  apply csSup_le ((Set.nonempty_of_mem c.point_mem).image _)
  rintro _ ⟨x,hx,rfl⟩
  nlinarith [c.competing_support x hx, hjoint x hx]

/-- From directional conjugacy to both error probabilities. The scale of `x` here
is the raw score `L * score H`. The finite-sample log moments may exceed their
conjugate approximations by `u` and `v`, uniformly over the competing family. -/
theorem testAtSupportingPlane {ι : Type*} (nomLaw : Measure ℝ) (compLaw : ι → Measure ℝ)
    (fixedCost : ι → E → ℝ) (hdom : ∀ j x, x ∈ Ω → comp x ≤ fixedCost j x)
    {b L C D ψ u v : ℝ} {κ : ι → ℝ} (hb : 0 ≤ b) (hL : 0 < L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (mgfN : ∫ x, exp x ∂nomLaw = exp ψ)
    (mgfC : ∀ j, ∫ x, exp (-c.ratio * x) ∂(compLaw j) = exp (κ j))
    (capN : nomLaw.tilted (fun y ↦ y) ≤ ENNReal.ofReal (C / √L) • volume)
    (capC : ∀ j, (compLaw j).tilted (fun x ↦ -c.ratio * x) ≤ ENNReal.ofReal (D / √L) • volume)
    (approxN : ψ ≤ L * diagnosticConjugate Ω c.score (fun x ↦ nom (x,b)) + u)
    (approxC : ∀ j, κ j ≤
      L * diagnosticConjugate Ω (fun x ↦ -c.ratio * c.score x) (fixedCost j) + v) :
    nomLaw.real (Ioi (L * c.score c.point)) ≤ C * exp (u-L*c.slope*(b-c.bias)) / √L * exp (-L) ∧
    ∀ j, (compLaw j).real (Iic (L * c.score c.point)) ≤
      (D/c.ratio) * exp v / √L * exp (-L) := by
  have hn := mul_le_mul_of_nonneg_left (c.nominalConjugate_le hb) hL.le
  have hn' : ψ - 1 * (L * c.score c.point) ≤ -L + (u - L*c.slope*(b-c.bias)) := by
    nlinarith
  have hc' (j : ι) : κ j + c.ratio * (L * c.score c.point) ≤ -L + v := by
    nlinarith [mul_le_mul_of_nonneg_left (c.competingConjugate_le (fixedCost j) (hdom j)) hL.le,
      approxC j]
  have h := twoContactErrors nomLaw compLaw hL zero_lt_one c.ratio_pos hC hD
    (by simpa using mgfN) mgfC (by simpa using capN) capC hn' hc'
  simpa using h

end SupportingContact
end Geometry

section Selection

/-- An eligible report can carry an arbitrary region, including a Euclidean ball. -/
structure Report (Θ : Type*) where
  region : Set Θ
  radius : ℝ

/-- The universal report is present initially. Insert one candidate if it is
eligible and no larger than the current report. -/
noncomputable def insertEligible {Θ : Type*} (base cand : Report Θ) (eligible : Bool) : Report Θ :=
  if eligible = true ∧ cand.radius ≤ base.radius then cand else base

theorem insertedRadius_le_base {Θ : Type*} (base cand : Report Θ) (e : Bool) :
    (insertEligible base cand e).radius ≤ base.radius := by
  unfold insertEligible
  split_ifs with h
  · exact h.2
  · rfl

theorem insertedRadius_le_candidate {Θ : Type*} (base cand : Report Θ) :
    (insertEligible base cand true).radius ≤ cand.radius := by
  unfold insertEligible
  split_ifs with h
  · rfl
  · exact le_of_lt (lt_of_not_ge (fun hh ↦ h ⟨rfl,hh⟩))

theorem insertedCovers {Θ : Type*} {base cand : Report Θ} {e : Bool} {θ : Θ}
    (hbase : θ ∈ base.region) (hcand : e = true → θ ∈ cand.region) :
    θ ∈ (insertEligible base cand e).region := by
  unfold insertEligible
  split_ifs with h
  · exact hcand h.1
  · exact hbase

/-- One rule tries both labels in a fixed order. The tie convention changes no bound. -/
noncomputable def selectTwo {Θ : Type*} (base one two : Report Θ) (a b : Bool) : Report Θ :=
  insertEligible (insertEligible base one a) two b

theorem selectTwo_spec {Θ : Type*} (base one two : Report Θ) (a b : Bool) (θ : Θ) :
    let out := selectTwo base one two a b
    (θ ∈ base.region → (a = true → θ ∈ one.region) → (b = true → θ ∈ two.region) → θ ∈ out.region) ∧
    (a = true → out.radius ≤ one.radius) ∧ (b = true → out.radius ≤ two.radius) := by
  dsimp only
  constructor
  · intro h0 h1 h2
    exact insertedCovers (insertedCovers h0 h1) h2
  constructor
  · rintro rfl
    exact (insertedRadius_le_base _ _ _).trans (insertedRadius_le_candidate _ _)
  · rintro rfl
    exact insertedRadius_le_candidate _ _

/-- A single failure bound for coverage and the true candidate's width. The two
test errors have separate roles. Selection of the other label can lose coverage,
while failure to select the true label can lose width. No independence is assumed. -/
theorem selectedJointError {X Θ : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (θ : Θ) (r : ℝ) (base cand out : X → Report Θ) (trueOn falseOn : X → Bool)
    (hcoverage : ∀ x, θ ∈ (base x).region → θ ∈ (cand x).region →
      falseOn x = false → θ ∈ (out x).region)
    (hwidth : ∀ x, trueOn x = true → (out x).radius ≤ (cand x).radius) :
    μ.real {x | θ ∉ (out x).region ∨ r < (out x).radius} ≤
      μ.real {x | θ ∉ (base x).region} + μ.real {x | θ ∉ (cand x).region ∨ r < (cand x).radius} +
      μ.real {x | falseOn x = true} + μ.real {x | trueOn x = false} := by
  let a := {x | θ ∉ (base x).region}
  let b := {x | θ ∉ (cand x).region ∨ r < (cand x).radius}
  let f := {x | falseOn x = true}
  let m := {x | trueOn x = false}
  have sub : {x | θ ∉ (out x).region ∨ r < (out x).radius} ⊆ a ∪ b ∪ f ∪ m := by
    intro x hx
    by_contra hgood
    simp only [a,b,f,m, Set.mem_union, Set.mem_ofPred_eq, not_or] at hgood
    have hbase := Classical.not_not.1 hgood.1.1.1
    have hcand := Classical.not_not.1 hgood.1.1.2.1
    have hr := le_of_not_gt hgood.1.1.2.2
    have hfalse : falseOn x = false := by cases h : falseOn x <;> simp_all
    have htrue : trueOn x = true := by cases h : trueOn x <;> simp_all
    rcases hx with hm | hw
    · exact hm (hcoverage x hbase hcand hfalse)
    · exact (not_lt_of_ge ((hwidth x htrue).trans hr)) hw
  calc
    _ ≤ μ.real (a ∪ b ∪ f ∪ m) := measureReal_mono sub
    _ ≤ (μ.real (a ∪ b ∪ f) + μ.real m) := measureReal_union_le _ _
    _ ≤ _ := by
      change _ ≤ μ.real a + μ.real b + μ.real f + μ.real m
      linarith [measureReal_union_le (μ := μ) (a ∪ b) f, measureReal_union_le (μ := μ) a b]

/-- The Boolean vote includes equality on the selected side. -/
noncomputable def lowerVote (a x : ℝ) : Bool := decide (x ≤ a)

theorem voteSelectionProbability {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (score : X → ℝ) (hm : Measurable score) (a : ℝ) :
    μ.real {x | lowerVote a (score x) = true} = (μ.map score).real (Iic a) := by
  rw [map_measureReal_apply hm measurableSet_Iic]
  congr 1
  ext x
  simp [lowerVote]

theorem voteRejectionProbability {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (score : X → ℝ) (hm : Measurable score) (a : ℝ) :
    μ.real {x | lowerVote a (score x) = false} = (μ.map score).real (Ioi a) := by
  rw [map_measureReal_apply hm measurableSet_Ioi]
  congr 1
  ext x
  simp [lowerVote]

/-- Both face-specific joint guarantees for the same smallest eligible report.
Each label test is a measurable score of the same original observations. -/
theorem selectTwoJointErrors {X Θ : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (θ : Θ) (r : ℝ) (base one two : X → Report Θ) (s₁ s₂ : X → ℝ)
    (m₁ : Measurable s₁) (m₂ : Measurable s₂) (a₁ a₂ : ℝ) :
    let out := fun x ↦ selectTwo (base x) (one x) (two x) (lowerVote a₁ (s₁ x)) (lowerVote a₂ (s₂ x))
    let error := μ.real {x | θ ∉ (out x).region ∨ r < (out x).radius}
    let baseMiss := μ.real {x | θ ∉ (base x).region}
    (error ≤ baseMiss + μ.real {x | θ ∉ (one x).region ∨ r < (one x).radius} +
      (μ.map s₂).real (Iic a₂) + (μ.map s₁).real (Ioi a₁)) ∧
    (error ≤ baseMiss + μ.real {x | θ ∉ (two x).region ∨ r < (two x).radius} +
      (μ.map s₁).real (Iic a₁) + (μ.map s₂).real (Ioi a₂)) := by
  dsimp only
  constructor
  · rw [← voteSelectionProbability μ s₂ m₂, ← voteRejectionProbability μ s₁ m₁]
    apply selectedJointError
    · intro x hb hc hf
      exact (selectTwo_spec _ _ _ _ _ θ).1 hb (fun _ ↦ hc) (fun h ↦ by simp_all)
    · intro x ht
      exact (selectTwo_spec _ _ _ _ _ θ).2.1 ht
  · rw [← voteSelectionProbability μ s₁ m₁, ← voteRejectionProbability μ s₂ m₂]
    apply selectedJointError
    · intro x hb hc hf
      exact (selectTwo_spec _ _ _ _ _ θ).1 hb (fun h ↦ by simp_all) (fun _ ↦ hc)
    · intro x ht
      exact (selectTwo_spec _ _ _ _ _ θ).2.2 ht

end Selection
end ConfidenceBalls.Contact
