module

public import ConfidenceBalls.Experiment
public import ConfidenceBalls.TraceTails

/-! A diagnostic energy test gives a finite-sample confidence ball under
unrestricted bias. The two covariance matrices can act in different
orthonormal bases. -/

@[expose] public section

namespace ConfidenceBalls.TraceEnvelope

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

noncomputable section

/-- Trace, trace of the square, and largest eigenvalue of a covariance. -/
structure Moments where
  trace : ℝ
  squares : ℝ
  largest : ℝ
  tr_nonneg : 0 ≤ trace
  sq_nonneg : 0 ≤ squares
  op_nonneg : 0 ≤ largest

def upper (p : Moments) (w x : ℝ) :=
  p.trace+w+2*√((p.squares+2*p.largest*w)*x)+2*p.largest*x

def lower (p : Moments) (w x : ℝ) := p.trace+w-2*√((p.squares+2*p.largest*w)*x)

def detectable (p : Moments) (x : ℝ) := 8*√(p.squares*x)+12*p.largest*x

theorem upper_nonneg (p : Moments) {w x : ℝ} (hw : 0≤w) (hx : 0≤x) :
    0 ≤ upper p w x := by
  have := p.tr_nonneg
  have := p.op_nonneg
  unfold upper
  positivity

theorem detectable_nonneg (p : Moments) {x : ℝ} (hx : 0≤x) : 0 ≤ detectable p x := by
  have := p.op_nonneg
  unfold detectable
  positivity

theorem upper_mono (p : Moments) {w w' x : ℝ} (hx : 0≤x) (hw : w≤w') :
    upper p w x ≤ upper p w' x := by
  have := p.op_nonneg
  unfold upper
  gcongr

theorem large_bias (p : Moments) {w x : ℝ} (hx : 0≤x) (hw : detectable p x < w) :
    upper p 0 x < lower p w x := by
  let a := √(p.squares*x)
  let b := p.largest*x
  have ha : 0≤a := sqrt_nonneg _
  have hb : 0≤b := mul_nonneg p.op_nonneg hx
  have hw' : 0≤w := (detectable_nonneg p hx).trans hw.le
  have he : √((p.squares+2*p.largest*w)*x) ≤ a+w/4+2*b := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have h' : a^2=p.squares*x := sq_sqrt (mul_nonneg p.sq_nonneg hx)
    have hcross := mul_nonneg ha (show 0≤w/4+2*b by positivity)
    dsimp [b] at *
    nlinarith [sq_nonneg (w/4-2*(p.largest*x))]
  change 8*a+12*p.largest*x<w at hw
  change p.trace+0+2*√((p.squares+2*p.largest*0)*x)+2*p.largest*x <
    p.trace+w-2*√((p.squares+2*p.largest*w)*x)
  simp only [mul_zero,add_zero]
  dsimp [a,b] at *
  linarith

/-- Both fluctuation terms are controlled by the spectrum of the trusted
covariance. No common eigenbasis is required for this comparison. -/
theorem numerical_envelope (C S : Moments) {T σ x : ℝ} (hT : 0 ≤ T) (hσ : 0 ≤ σ) (hx : 0 ≤ x)
    (hC : C.squares ≤ σ*T) (hS : S.squares ≤ σ*T)
    (hc : C.largest ≤ σ) (hs : S.largest ≤ σ) :
    upper C (detectable S x) x ≤ C.trace + 28*(√(T*σ*x)+σ*x) := by
  let a := √(T*σ*x)
  let b := σ*x
  let w := detectable S x
  have ha : 0≤a := sqrt_nonneg _
  have hb : 0≤b := mul_nonneg hσ hx
  have hw : 0≤w := detectable_nonneg S hx
  have hw' : w ≤ 8*a+12*b := by
    have hg : S.squares*x≤T*σ*x := by rw [mul_comm T]; gcongr
    dsimp [w,detectable,a,b]
    calc
      _ ≤ 8*√(T*σ*x)+12*σ*x := by gcongr
      _ = _ := by ring
  have hu : √((C.squares+2*C.largest*w)*x) ≤ a+w/2+b := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have hc' : (C.squares+2*C.largest*w)*x ≤ T*σ*x + 2*b*w := by
      change _ ≤ T*σ*x+2*(σ*x)*w
      rw [add_mul]
      have hterm : C.squares*x≤T*σ*x := by rw [mul_comm T]; gcongr
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hw) hx]
    have ha' : a^2=T*σ*x := sq_sqrt (by positivity)
    apply hc'.trans
    nlinarith [sq_nonneg (w/2-b),mul_nonneg ha (show 0≤w/2+b by positivity)]
  have he : 2*C.largest*x≤2*b := by dsimp [b]; nlinarith [mul_le_mul_of_nonneg_right hc hx]
  change C.trace+w+2*√((C.squares+2*C.largest*w)*x)+2*C.largest*x ≤ C.trace+28*(a+b)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

def report (t R : ℝ) (p : E × E) : E × ℝ≥0∞ :=
  (p.1, if ‖p.2‖^2≤t then ENNReal.ofReal (√R) else ⊤)

theorem measurable_report (t R : ℝ) : Measurable (@report E _ t R) :=
  measurable_fst.prodMk (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    measurable_const measurable_const)

def rule (t R : ℝ) : Experiment.Rule (E × E) E :=
  Kernel.deterministic (report t R) (measurable_report t R)

instance (t R : ℝ) : IsMarkovKernel (rule (E := E) t R) := by unfold rule; infer_instance

omit [MeasurableSpace E] [BorelSpace E] in
private theorem covers {R : ℝ} (hR : 0≤R) {x θ : E} (h : ‖x-θ‖^2 ≤ R) :
    edist x θ ≤ ENNReal.ofReal (√R) := by
  rw [edist_dist,dist_eq_norm]
  apply ENNReal.ofReal_le_ofReal
  exact (le_sqrt (norm_nonneg _) hR).mpr h

/-- The probability assumptions concern only the two observed squared norms.
They allow arbitrary dependence between anchor and diagnostic errors. -/
theorem screened_feasible (P : E × E → Measure (E × E)) (C S : Moments)
    {x : ℝ} (hx : 0≤x) (δ : ℝ≥0∞)
    (hA : ∀ θ m, P (θ,m) {z | upper C (‖m‖^2) x < ‖z.1-θ‖^2} ≤ δ)
    (hD : ∀ θ m, P (θ,m) {z | ‖z.2‖^2 < lower S (‖m‖^2) x} ≤ δ)
    (h0 : ∀ θ, P (θ,0) {z | upper S 0 x < ‖z.2‖^2} ≤ δ) :
    Experiment.feasible P Prod.fst univ {p | p.2=0}
      (ENNReal.ofReal √(upper C (detectable S x) x)) (δ+δ) := by
  let t := upper S 0 x
  let R := upper C (detectable S x) x
  have hR : 0≤R := upper_nonneg C (detectable_nonneg S hx) hx
  have hsmall (θ m : E) (hw : ‖m‖^2 ≤ detectable S x) :
      P (θ,m) {z | R < ‖z.1-θ‖^2} ≤ δ :=
    (measure_mono (fun _ hz => lt_of_le_of_lt (upper_mono C hx hw) hz)).trans (hA θ m)
  refine ⟨rule t R,inferInstance,?_,?_⟩
  · intro ⟨θ,m⟩ _
    rw [rule,Measure.deterministic_comp_eq_map,Measure.map_apply (measurable_report _ _)
      (Experiment.measurable_failure _ _)]
    apply le_trans _ (le_add_right le_rfl : δ≤δ+δ)
    by_cases hw : ‖m‖^2 ≤ detectable S x
    · apply (measure_mono ?_).trans (hsmall θ m hw)
      rintro ⟨a,y⟩ hf
      change R < ‖a-θ‖^2
      by_contra! h
      by_cases hy : ‖y‖^2≤t
      · exact (not_lt.mpr (covers hR h)) (by simpa [Experiment.failure,report,hy] using hf)
      · simp [Experiment.failure,report,hy] at hf
    · apply (measure_mono ?_).trans (hD θ m)
      rintro ⟨a,y⟩ hf
      by_cases hy : ‖y‖^2≤t
      · exact hy.trans_lt (large_bias S hx (lt_of_not_ge hw))
      · simp [Experiment.failure,report,hy] at hf
  · rintro ⟨θ,m⟩ hm
    change m=0 at hm
    subst m
    rw [rule,Measure.deterministic_comp_eq_map,Measure.map_apply (measurable_report _ _)
      (Experiment.measurable_failure _ _)]
    let A : Set (E × E) := {z | R<‖z.1-θ‖^2}
    let D : Set (E × E) := {z | t<‖z.2‖^2}
    apply (measure_mono (t := A∪D) ?_).trans
    · apply (measure_union_le _ _).trans
      exact add_le_add (hsmall θ 0 (by simpa using detectable_nonneg S hx)) (h0 θ)
    · rintro ⟨a,y⟩ hf
      by_cases hy : ‖y‖^2 ≤ t
      · left
        change R<‖a-θ‖^2
        by_contra! h
        exact (not_lt.mpr (covers hR h)) (by simpa [Experiment.failure,report,hy,R] using hf)
      · exact Or.inr (lt_of_not_ge hy)

end
end ConfidenceBalls.TraceEnvelope
