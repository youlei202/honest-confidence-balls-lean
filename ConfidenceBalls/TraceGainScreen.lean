module

public import ConfidenceBalls.TraceGainExperiment

/-! A finite-sample confidence ball using a projected diagnostic and a
partial regression center. Its coverage holds for every diagnostic mean;
the joint radius bound holds when the diagnostic is unbiased. -/

@[expose] public section

namespace ConfidenceBalls.TraceGain

open Set Real Matrix TraceGaussian TraceQuantile TraceExperiment TraceEnvelope MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Matrix

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem supported_eq {C R T : Matrix ι ι ℝ} (hC : C.PosSemidef) (hR : R.PosSemidef)
    (hT : T.PosSemidef) (he : C+R=T) (m : E ι) {h M : ℝ} (hh : admissible hT.isHermitian.eigenvalues h)
    (hs : ∀ i, M < factor hT.isHermitian.eigenvalues h i →
      mat (hT.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ m i=0) :
    moment (multivariateGaussian m C) h ≤
      ENNReal.ofReal (exp (Spectral.logMoment hT.isHermitian.eigenvalues 0 h-h*R.trace+h*M*‖m‖^2)) := by
  subst T; exact supported_moment hC hR m hh hs

omit [DecidableEq ι] in
private theorem covers {r : ℝ} {a θ : E ι} (h : ‖a-θ‖^2≤r) :
    edist a θ ≤ ENNReal.ofReal (√r) := by
  rw [edist_dist,dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal ((le_sqrt (norm_nonneg _) ((sq_nonneg _).trans h)).mpr h)

private theorem prob_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : Set Ω} {x : ℝ} (h : μ.real s≤exp (-x)) : μ s ≤ ENNReal.ofReal (exp (-x)) := by
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h

def gainWidth (a : ι → ℝ) (h e M x t w : ℝ) :=
  (x+Spectral.logMoment a 0 h)/h-(2*e-e^2)*t+e^2*M*w

theorem finite_gain {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ)
    {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (heq : T=C+K*Kᵀ)
    {Q : Matrix κ κ ℝ} (hQ : Qᵀ=Q) (hP : Q*Q=Q)
    {h M e x : ℝ} (hh : admissible hT.isHermitian.eigenvalues h)
    (hM : 0≤M) (he : 0≤2*e-e^2) (hx : 0<x)
    (hs : ∀ (y : E κ) i, M < factor hT.isHermitian.eigenvalues h i →
      mat (hT.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ (mat (K*Q) y) i=0) :
    let F := K*Q
    let S := F*Fᵀ
    let w := detectable (spectrum S (gram_nonneg F)) x
    let r := gainWidth hT.isHermitian.eigenvalues h e M x S.trace w
    let δ := ENNReal.ofReal (exp (-x))
    Experiment.feasible (original C K) Prod.fst univ {p | p.2=0} (ENNReal.ofReal √r) (δ+δ) := by
  let F := K*Q
  let S := F*Fᵀ
  let B := K-e • F
  let H := C+B*Bᵀ
  let R := (2*e-e^2) • S
  let v := spectrum S (gram_nonneg F)
  let t := upper v 0 x
  let w := detectable v x
  let r := gainWidth hT.isHermitian.eigenvalues h e M x S.trace w
  let δ := ENNReal.ofReal (exp (-x))
  let P := canonical C K
  let A (z : E ι × E κ) := z.1+mat B z.2
  let D (z : E ι × E κ) := mat F z.2
  let report' (z : E ι × E κ) := report t r (A z,D z)
  have mr : Measurable report' := (measurable_report t r).comp (by dsimp [A,D]; fun_prop)
  have hi : H+R=T := (center_covariance C K hQ hP e).trans heq.symm
  have hh0 : 0<h := hh.1
  have hsmall (θ : E ι) (b : E κ) (hw : ‖mat F b‖^2≤w) :
      P (θ,b) {z | r<‖A z-θ‖^2} ≤ δ := by
    let m := -(e • mat F b)
    have hmg := supported_eq (hC.add (gram_nonneg B)) ((gram_nonneg F).smul he) hT hi m hh
      (M := M) (by intro i hib; change mat _ (-(e • mat F b)) i=0
                   rw [map_neg,map_smul];simp [show mat (hT.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ (mat F b) i=0 from hs b i hib])
    have hn : ‖m‖^2=e^2*‖mat F b‖^2 := by simp [m,norm_smul,mul_pow,Real.norm_eq_abs]
    have ht : R.trace=(2*e-e^2)*S.trace := by rw [show R=(2*e-e^2) • S from rfl,Matrix.trace_smul,smul_eq_mul]
    have hhr : Spectral.logMoment hT.isHermitian.eigenvalues 0 h-h*R.trace+h*M*‖m‖^2+x ≤ h*r := by
      rw [ht,hn]
      dsimp [r,gainWidth]
      have hcan : h*((x+Spectral.logMoment hT.isHermitian.eigenvalues 0 h)/h)=x+Spectral.logMoment hT.isHermitian.eigenvalues 0 h := by field_simp
      linarith [mul_le_mul_of_nonneg_left hw (show 0≤h*M*e^2 by positivity)]
    have hl := center_law hC K F e θ b
    apply (hl.measure_preimage (s := {y | r<‖y‖^2}) (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet).le.trans
    exact chernoff_of_moment _ hh0 hmg hhr
  have hlarge (θ : E ι) (b : E κ) :
      P (θ,b) {z | ‖D z‖^2 < lower v (‖mat F b‖^2) x} ≤ δ := by
    have hl := diagnostic_law C K F θ b
    apply (hl.measure_preimage (s := {y | ‖y‖^2 < lower v (‖mat F b‖^2) x})
      (measurableSet_lt (by fun_prop) measurable_const).nullMeasurableSet).le.trans
    exact prob_bound (tails_op (gram_nonneg F) (mat F b) hx).2
  have hzero (θ : E ι) : P (θ,0) {z | t<‖D z‖^2} ≤ δ := by
    have hl := diagnostic_law C K F θ 0
    rw [map_zero] at hl
    apply (hl.measure_preimage (s := {y | t<‖y‖^2}) (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet).le.trans
    exact prob_bound (by simpa [t,upper,v,TraceExperiment.spectrum,S] using (tails_op (gram_nonneg F) 0 hx).1)
  have hcan : Experiment.feasible P Prod.fst univ {p | p.2=0} (ENNReal.ofReal √r) (δ+δ) := by
    refine ⟨Kernel.deterministic report' mr,inferInstance,?_,?_⟩
    · rintro ⟨θ,b⟩ _
      rw [Measure.deterministic_comp_eq_map,Measure.map_apply mr (Experiment.measurable_failure _ _)]
      apply le_trans _ (le_add_right le_rfl : δ≤δ+δ)
      by_cases hw : ‖mat F b‖^2≤w
      · apply (measure_mono ?_).trans (hsmall θ b hw)
        intro z hz
        change r<‖A z-θ‖^2
        by_contra! h
        have hc := covers h
        by_cases hy : ‖D z‖^2≤t <;> simp [Experiment.failure,report',report,hy,hc.not_gt] at hz
      · apply (measure_mono ?_).trans (hlarge θ b)
        intro z hz
        by_cases hy : ‖D z‖^2≤t
        · exact hy.trans_lt (large_bias v hx.le (lt_of_not_ge hw))
        · simp [Experiment.failure,report',report,hy] at hz
    · rintro ⟨θ,b⟩ hb
      change b=0 at hb
      subst b
      rw [Measure.deterministic_comp_eq_map,Measure.map_apply mr (Experiment.measurable_failure _ _)]
      apply (measure_mono (t := {z | r<‖A z-θ‖^2} ∪ {z | t<‖D z‖^2}) ?_).trans
      · apply (measure_union_le _ _).trans
        exact add_le_add (hsmall θ 0 (by simpa using detectable_nonneg v hx.le)) (hzero θ)
      · intro z hz
        by_cases hy : ‖D z‖^2≤t
        · left
          change r<‖A z-θ‖^2
          by_contra! h
          have hc := covers h
          simp [Experiment.failure,report',report,hy,hc.not_gt] at hz
        · exact Or.inr (lt_of_not_ge hy)
  let g (z : E ι × E κ) := (z.1-mat K z.2,z.2)
  have hg : Measurable g := by dsimp [g];fun_prop
  apply Sufficiency.feasible_of_simulation P (original C K) (Kernel.deterministic g hg) _ Prod.fst univ {p | p.2=0} hcan
  intro p
  rw [Measure.deterministic_comp_eq_map]
  exact (residualize C K p).map_eq

end
end ConfidenceBalls.TraceGain
