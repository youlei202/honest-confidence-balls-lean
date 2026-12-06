module

public import ConfidenceBalls.RawMedian
public import Mathlib.Probability.Moments.Variance

/-! Block means and their medians for actual independent row groups.
The distribution and the random statistic are explicit throughout. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

noncomputable section

def blockAverage {Ω : Type*} (m : ℕ) (f : Ω→ℝ) (x : Fin m→Ω) :=
  (1/(m:ℝ))*∑ i,f (x i)

theorem measurable_blockAverage {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) {f : Ω→ℝ} (hf : Measurable f) :
    Measurable (blockAverage m f) := by unfold blockAverage;fun_prop

theorem block_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0<m) (f : Ω→ℝ) (hf : MemLp f 2 P) :
    let Q := Measure.pi (fun _ : Fin m => P)
    MemLp (blockAverage m f) 2 Q ∧
      (∫ x,blockAverage m f x ∂Q)=∫ x,f x ∂P ∧
      variance (blockAverage m f) Q=variance f P/(m:ℝ) := by
  let Q := Measure.pi (fun _ : Fin m => P)
  have he (i : Fin m) := measurePreserving_eval (fun _ : Fin m => P) i
  have H (i : Fin m) : MemLp (fun x : Fin m→Ω => f (x i)) 2 Q := hf.comp_measurePreserving (he i)
  have hsum : MemLp (fun x : Fin m→Ω => ∑ i,f (x i)) 2 Q := memLp_finsetSum _ (fun i _ => H i)
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  refine ⟨hsum.const_mul (1/(m:ℝ)),?_,?_⟩
  · have hh (i : Fin m) : (∫ x,f (x i) ∂Q)=∫ x, f x ∂P := by
      have hg : AEStronglyMeasurable f (Q.map (Function.eval i)) := by rw [(he i).map_eq];exact hf.aestronglyMeasurable
      have hh' := integral_map (he i).measurable.aemeasurable hg
      rw [(he i).map_eq] at hh'
      exact hh'.symm
    change (∫ x,(1/(m:ℝ))*(∑ i,f (x i)) ∂Q)=_
    rw [integral_const_mul,integral_finsetSum (f := fun i (x : Fin m→Ω) => f (x i)) _ (fun i _ => (H i).integrable one_le_two)]
    simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hm'.ne']
  · have hvar := variance_sum_pi (μ := fun _ : Fin m => P) (X := fun _ => f) (fun _ => hf)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hvar
    unfold blockAverage
    rw [variance_const_mul]
    have heq : (fun x : Fin m→Ω => ∑ i,f (x i))=∑ i : Fin m, fun x => f (x i) := by ext;simp
    rw [heq,hvar]
    field_simp [hm'.ne']

theorem block_chebyshev {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0<m) (f : Ω→ℝ) (hf : MemLp f 2 P) {r : ℝ} (hr : 0<r) :
    Measure.pi (fun _ : Fin m => P) {x | r < |blockAverage m f x-(∫ z,f z ∂P)|} ≤
      ENNReal.ofReal (variance f P/(m:ℝ)/r^2) := by
  obtain ⟨hI,hμ,hvar⟩ := block_moments P hm f hf
  have H := meas_ge_le_variance_div_sq hI hr
  rw [hμ,hvar] at H
  apply (measure_mono _).trans H
  intro x hx
  exact le_of_lt (show r < |blockAverage m f x-(∫ z,f z ∂P)| from hx)

def pilotLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (m k : ℕ) :=
  Measure.pi (fun _ : Fin (2*k+1) => Measure.pi (fun _ : Fin m => P))

def medianMean {Ω : Type*} (m k : ℕ) (f : Ω→ℝ) (x : Fin (2*k+1)→Fin m→Ω) :=
  blockMedian k (fun i => blockAverage m f (x i))

theorem measurable_medianMean {Ω : Type*} [MeasurableSpace Ω] (m k : ℕ) {f : Ω→ℝ} (hf : Measurable f) :
    Measurable (medianMean m k f) :=
  (measurable_blockMedian k).comp (Measurable.of_eval (fun i => (measurable_blockAverage m hf).comp
    (measurable_pi_apply i : Measurable (fun x : Fin (2*k+1)→Fin m→Ω => x i))))

/-- Robust estimation of any scalar row projection under an ordinary
variance bound, with independent block sampling and no restrictions on
the unknown value of the mean. -/
theorem medianMean_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0<m) (k : ℕ) (f : Ω→ℝ) (hf : MemLp f 2 P) {r : ℝ} (hr : 0<r)
    (hsize : 16*variance f P≤(m:ℝ)*r^2) :
    pilotLaw P m k {x | r < |medianMean m k f x-(∫ z,f z ∂P)|}≤ENNReal.ofReal (exp (-(k:ℝ))) := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  apply median_exponential
  apply (block_chebyshev P hm f hf hr).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ (sq_pos_of_pos hr),div_le_iff₀ hm']
  nlinarith only [hsize]

end
end ConfidenceBalls.Raw
