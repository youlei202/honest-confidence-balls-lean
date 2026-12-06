module

public import ConfidenceBalls.TraceGaussian
public import ConfidenceBalls.TraceEnvelope
public import ConfidenceBalls.TraceLocation
public import ConfidenceBalls.Sufficiency

/-! The covariance criterion in the Gaussian experiment with a trusted
observation and a whitened diagnostic. Subtracting the linear regression
from the observation makes the two noises independent. -/

@[expose] public section

namespace ConfidenceBalls.TraceExperiment

open MeasureTheory ProbabilityTheory Matrix Real Set TraceGaussian TraceEnvelope
open scoped ENNReal

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def spectrum (C : Matrix ι ι ℝ) (hC : C.PosSemidef) : Moments where
  trace := C.trace
  squares := (C*C).trace
  largest := ‖mat C‖
  tr_nonneg := hC.trace_nonneg
  sq_nonneg := by
    have := (Matrix.posSemidef_conjTranspose_mul_self C).trace_nonneg
    rwa [hC.isHermitian.eq] at this
  op_nonneg := norm_nonneg _

def collapsed (C S : Matrix ι ι ℝ) (p : E ι × E ι) :=
  (multivariateGaussian (p.1-p.2) C).prod (multivariateGaussian p.2 S)

def canonical (C : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (p : E ι × E κ) :=
  (multivariateGaussian (p.1-mat K p.2) C).prod (multivariateGaussian p.2 (1:Matrix κ κ ℝ))

def original (C : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (p : E ι × E κ) :=
  (canonical C K p).map (fun z => (z.1+mat K z.2,z.2))

def width (C : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (L : ℝ) :=
  Experiment.radius (original C K) Prod.fst univ {p | p.2=0} (ENNReal.ofReal (exp (-L)))

theorem project (C : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (p : E ι × E κ) :
    MeasurePreserving (fun z : E ι × E κ => (z.1,mat K z.2)) (canonical C K p)
      (collapsed C (K*Kᵀ) (p.1,mat K p.2)) := by
  exact (MeasurePreserving.id _).prod (unit_linear_image K p.2)

theorem residualize (C : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (p : E ι × E κ) :
    MeasurePreserving (fun z : E ι × E κ => (z.1-mat K z.2,z.2)) (original C K p) (canonical C K p) := by
  refine ⟨by fun_prop,?_⟩
  rw [original,Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id using 2
  funext z
  simp

private theorem prob_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {s : Set α} {x : ℝ} (h : μ.real s≤exp (-x)) : μ s ≤ ENNReal.ofReal (exp (-x)) := by
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h

theorem collapsed_width {C S : Matrix ι ι ℝ} (hC : C.PosSemidef) (hS : S.PosSemidef)
    {x : ℝ} (hx : 0<x) :
    Experiment.feasible (collapsed C S) Prod.fst univ {p | p.2=0}
      (ENNReal.ofReal √(upper (spectrum C hC) (detectable (spectrum S hS) x) x))
      (ENNReal.ofReal (exp (-x))+ENNReal.ofReal (exp (-x))) := by
  let c := spectrum C hC
  let s := spectrum S hS
  have hd (θ m : E ι) : MeasurePreserving Prod.snd (collapsed C S (θ,m)) (multivariateGaussian m S) :=
    measurePreserving_snd
  apply screened_feasible _ c s hx.le
  · intro θ m
    have h : MeasurePreserving (fun z : E ι × E ι => z.1-θ) (collapsed C S (θ,m))
        (multivariateGaussian (-m) C) := by
      have hh := (translate (θ-m) (-θ) C).comp
        (measurePreserving_fst (μ := multivariateGaussian (θ-m) C) (ν := multivariateGaussian m S))
      simp only [show -θ+(θ-m) = -m by abel] at hh
      convert hh using 1
      · funext z
        simp [sub_eq_add_neg,add_comm]
      · rfl
    have hm : MeasurableSet {y : E ι | upper c (‖m‖^2) x<‖y‖^2} := measurableSet_lt measurable_const (by fun_prop)
    apply (h.measure_preimage hm.nullMeasurableSet).le.trans
    exact prob_bound (by simpa only [c,spectrum,upper,norm_neg] using (tails_op hC (-m) hx).1)
  · intro θ m
    have hm : MeasurableSet {y : E ι | ‖y‖^2<lower s (‖m‖^2) x} := measurableSet_lt (by fun_prop) measurable_const
    apply ((hd θ m).measure_preimage hm.nullMeasurableSet).le.trans
    exact prob_bound (tails_op hS m hx).2
  · intro θ
    have hm : MeasurableSet {y : E ι | upper s 0 x<‖y‖^2} := measurableSet_lt measurable_const (by fun_prop)
    apply ((hd θ 0).measure_preimage hm.nullMeasurableSet).le.trans
    exact prob_bound (by simpa only [s,spectrum,upper,norm_zero,zero_pow (by decide : 2≠0)] using (tails_op hS 0 hx).1)

theorem feasibility_transfer (C : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) {r δ : ℝ≥0∞}
    (h : Experiment.feasible (collapsed C (K*Kᵀ)) Prod.fst univ {p | p.2=0} r δ) :
    Experiment.feasible (original C K) Prod.fst univ {p | p.2=0} r δ := by
  let f (z : E ι × E κ) := (z.1-mat K z.2,mat K z.2)
  have hf : Measurable f := by dsimp [f]; fun_prop
  let sim := Kernel.deterministic f hf
  let p' (p : E ι × E κ) := (p.1,mat K p.2)
  apply Sufficiency.feasible_of_simulation (fun p => collapsed C (K*Kᵀ) (p' p))
    (original C K) sim _ Prod.fst univ {p | p.2=0}
  · obtain ⟨k,hk,hcov,hw⟩ := h
    exact ⟨k,hk,fun p _ => hcov (p' p) trivial,fun p hp => hw (p' p) (by
      change mat K p.2=0; rw [show p.2=0 from hp,map_zero])⟩
  · intro p
    rw [show sim=Kernel.deterministic f hf from rfl,Measure.deterministic_comp_eq_map]
    exact ((project C K p).comp (residualize C K p)).map_eq

theorem radius_upper {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ)
    {L : ℝ} (hL : 0<L) :
    let S := K*Kᵀ
    let hS : S.PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose K
    let x := L+log 2
    Experiment.radius (original C K) Prod.fst univ {p | p.2=0} (ENNReal.ofReal (exp (-L))) ≤
      ENNReal.ofReal √(upper (spectrum C hC) (detectable (spectrum S hS) x) x) := by
  dsimp only
  apply sInf_le
  apply feasibility_transfer
  have hs : (K*Kᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose K
  have hx : 0<L+log 2 := by linarith [log_pos (by norm_num : (1:ℝ)<2)]
  have he : ENNReal.ofReal (exp (-(L+log 2)))+ENNReal.ofReal (exp (-(L+log 2))) =
      ENNReal.ofReal (exp (-L)) := by
    rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,neg_add,exp_add,exp_neg (log 2),
      exp_log (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  simpa only [he] using collapsed_width hC hs hx

end
end ConfidenceBalls.TraceExperiment
