module

public import ConfidenceBalls.SingleLowerGaussian

/-! The original two-study experiment, expressed in anchor-noise and
diagnostic coordinates. Integrating a freely varying bias against a
centered Gaussian prior gives the comparison covariance exactly. -/

@[expose] public section

namespace ConfidenceBalls.SingleLower

open Set Metric MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

def shiftNormal (b : E) := (stdGaussian E).map (fun z => b+z)

instance (b : E) : IsProbabilityMeasure (shiftNormal b) := by unfold shiftNormal; infer_instance

def noiseDiagnostic (p : E × E) : E × E := (p.1,p.2-p.1)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
@[fun_prop] theorem measurable_noiseDiagnostic [SecondCountableTopology E] :
    Measurable (@noiseDiagnostic E _) := by unfold noiseDiagnostic; fun_prop

def noisePair (b : E) := ((stdGaussian E).prod (shiftNormal b)).map noiseDiagnostic

instance (b : E) : IsProbabilityMeasure (noisePair b) :=
  (Measure.isProbabilityMeasure_map_iff measurable_noiseDiagnostic.aemeasurable).mpr inferInstance

theorem anchor_marginal (b : E) : (noisePair b).map Prod.fst = stdGaussian E := by
  rw [noisePair,Measure.map_map measurable_fst measurable_noiseDiagnostic]
  change ((stdGaussian E).prod (shiftNormal b)).map Prod.fst = stdGaussian E
  simp

/-- Two independent observations with common location and external bias. -/
theorem observation_law (θ b : E) :
    (noisePair b).map (observed θ) = (shiftNormal θ).prod (shiftNormal (θ+b)) := by
  rw [noisePair,Measure.map_map (measurable_observed θ) measurable_noiseDiagnostic]
  simp only [shiftNormal]
  have h : ((stdGaussian E).prod ((stdGaussian E).map (fun z => b+z))) =
      ((stdGaussian E).prod (stdGaussian E)).map (Prod.map id (fun z => b+z)) := by
    simpa using Measure.map_prod_map (stdGaussian E) (stdGaussian E) measurable_id
      (show Measurable (fun z => b+z) by fun_prop)
  rw [h,Measure.map_map ((measurable_observed θ).comp measurable_noiseDiagnostic) (by fun_prop),
    Measure.map_prod_map (stdGaussian E) (stdGaussian E) (f := (θ+·)) (g := (θ+b+·)) (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp [Function.comp_def,noiseDiagnostic,observed,Prod.map,add_comm,add_left_comm,add_assoc]

omit [BorelSpace E] in
theorem normalScale_one : normalScale (E := E) 1 = stdGaussian E := by
  simp [normalScale]

/-- Convolution of two independent scaled standard Gaussian vectors. -/
theorem normalScale_add {a b c : ℝ} (h : a^2+b^2=c^2) :
    ((normalScale (E := E) a).prod (normalScale b)).map (fun p => p.1+p.2) = normalScale c := by
  apply Measure.ext_of_charFun
  rw [charFun_map_add_prod_eq_mul]
  funext t
  simp only [normalScale,Pi.mul_apply,charFun_map_smul,charFun_stdGaussian,← Complex.exp_add]
  have hr (j : ℝ) : ‖j•t‖^2 = j^2*‖t‖^2 := by rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hh : ‖a•t‖^2+‖b•t‖^2=‖c•t‖^2 := by simp_rw [hr]; linear_combination h*‖t‖^2
  have hc := congrArg (fun y : ℝ => (y : ℂ)) hh
  push_cast at hc
  apply congrArg Complex.exp
  linear_combination -hc/2

theorem diagnostic_marginal (b : E) :
    (noisePair b).map Prod.snd = (normalScale √2).map (fun z => b+z) := by
  rw [noisePair,shiftNormal,Measure.map_map measurable_snd measurable_noiseDiagnostic]
  have hs : (stdGaussian E).map (fun g : E => -g) = stdGaussian E := by
    simpa only [normalScale_one] using (normalScale_symmetric (E := E) 1).map_eq
  have hz : normalScale (E := E) √2 =
      ((stdGaussian E).prod (stdGaussian E)).map (fun z : E × E => z.1+z.2) := by
    simpa only [normalScale_one] using (normalScale_add (E := E) (a := 1) (b := 1) (c := √2)
      (by rw [sq_sqrt (by norm_num : (0:ℝ)≤2)]; norm_num)).symm
  have hadd := Measure.map_prod_map (stdGaussian E) (stdGaussian E) (f := id) (g := (b+·))
    measurable_id (by fun_prop)
  rw [Measure.map_id] at hadd
  have hneg := Measure.map_prod_map (stdGaussian E) (stdGaussian E) (f := fun z => -z) (g := id)
    measurable_neg measurable_id
  rw [hs,Measure.map_id] at hneg
  rw [hadd,hz,Measure.map_map (measurable_snd.comp measurable_noiseDiagnostic) (by fun_prop)]
  conv_rhs => rw [Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [hneg,Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  dsimp [noiseDiagnostic]
  abel

def missAt (κ : Experiment.Rule E E) (p : E × E) := κ (p.2-p.1) (Experiment.failure (-p.1) ⊤)

theorem measurable_missAt (κ : Experiment.Rule E E) [IsMarkovKernel κ] : Measurable (missAt κ) := by
  let k : Kernel (E × E) (Report E) := κ.comap (fun p : E × E => p.2-p.1) (by fun_prop)
  exact Kernel.measurable_kernel_prodMk_left (κ := k)
    (show MeasurableSet {z : (E × E) × Report E | z.2 ∈ Experiment.failure (-z.1.1) ⊤} by
      change MeasurableSet ({z : (E × E) × Report E | z.2.2 < edist z.2.1 (-z.1.1)} ∪
        {z : (E × E) × Report E | ⊤ < z.2.2})
      exact (measurableSet_lt (by fun_prop) (by fun_prop)).union (measurableSet_lt measurable_const (by fun_prop)))

theorem true_miss_integral (b : E) (κ : Experiment.Rule E E) [IsMarkovKernel κ] :
    offsetRisk (noisePair b) κ ⊤ =
      ∫⁻ v, ∫⁻ u, missAt κ (u,v) ∂stdGaussian E ∂shiftNormal b := by
  let f (z : E × E) := κ z.2 (Experiment.failure (-z.1) ⊤)
  have he : f = missAt κ ∘ (fun p : E × E => (p.1,p.1+p.2)) := by
    funext p
    simp [f,missAt]
  have hf : Measurable f := he ▸ (measurable_missAt _).comp (by fun_prop)
  rw [offsetRisk,noisePair,lintegral_map hf measurable_noiseDiagnostic]
  exact lintegral_prod_symm' _ (measurable_missAt κ)

/-- Honesty uniform in the bias implies coverage against every inflated
external variance c≥1. The proof averages over a genuine bias prior. -/
theorem inflated_coverage (κ : Experiment.Rule E E) [IsMarkovKernel κ]
    {δ : ℝ≥0∞} (hcov : ∀ b, offsetRisk (noisePair b) κ ⊤ ≤ δ)
    {c : ℝ} (hc : 1 ≤ c) :
    ∫⁻ v, ∫⁻ u, missAt κ (u,v) ∂stdGaussian E ∂normalScale √c ≤ δ := by
  have he : ((normalScale (E := E) √(c-1)).prod (stdGaussian E)).map (fun z => z.1+z.2) =
      normalScale √c := by
    simpa only [normalScale_one] using normalScale_add (E := E) (a := √(c-1)) (b := 1) (c := √c)
      (by rw [sq_sqrt (sub_nonneg.mpr hc),sq_sqrt (zero_le_one.trans hc)]; ring)
  let f (v : E) := ∫⁻ u, missAt κ (u,v) ∂stdGaussian E
  have hf : Measurable f := (measurable_missAt κ).lintegral_prod_left'
  change (∫⁻ v, f v ∂normalScale √c) ≤ δ
  rw [← he,lintegral_map hf (by fun_prop)]
  have hm : Measurable (fun z : E × E => f (z.1+z.2)) := hf.comp (by fun_prop)
  rw [lintegral_prod _ hm.aemeasurable]
  have hcond (b : E) : (∫⁻ z, f (b+z) ∂stdGaussian E) ≤ δ := by
    have hh := hcov b
    rw [true_miss_integral] at hh
    change (∫⁻ v, f v ∂(stdGaussian E).map (fun z => b+z)) ≤ δ at hh
    rwa [lintegral_map hf (by fun_prop)] at hh
  simpa only [lintegral_const,measure_univ,mul_one] using
    (lintegral_mono (μ := normalScale (E := E) √(c-1)) (g := fun _ => δ) hcond)

end
end ConfidenceBalls.SingleLower
