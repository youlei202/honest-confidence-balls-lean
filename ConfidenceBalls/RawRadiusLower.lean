module

public import ConfidenceBalls.RawGaussianSample

/-! The Gaussian lower bound for the actual minimax confidence-ball
radius on the entire moment class, at each specified covariance when
coverage is required over all allowed covariance factors. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

theorem standard_isotropic (d : ℕ) : IsotropicRow (stdGaussian (V d)) 0 := by
  let G := stdGaussian (V d)
  have he (u : V d) : (fun x : V d => ⟪x,u⟫)=innerSL ℝ u := funext (fun x => real_inner_comm u x)
  have hmean (u : V d) : (∫x,⟪x,u⟫ ∂G)=0 := by rw [he];exact integral_strongDual_stdGaussian _
  have hvar (u : V d) : moment2 G u=‖u‖^2 := by
    have H := variance_dual_stdGaussian (innerSL ℝ u)
    rw [← he,variance_eq_integral (by fun_prop),hmean] at H
    simpa only [moment2,sub_zero,innerSL_apply_norm] using H
  refine ⟨hmean,?_,?_⟩ <;> intro t <;> rw [hvar] <;> simp

structure RowMember (d : ℕ) (moment : Measure (V d)→Prop) where
  law : Measure (V d)
  probability : IsProbabilityMeasure law
  standardized : IsotropicRow law 0
  regular : moment law

def rawModel {d : ℕ} {S Θ : Type*} (moment : Measure (V d)→Prop) (F : S→V d≃L[ℝ] V d) (μ : Θ→V d) (n : ℕ)
    (s : S×Θ×RowMember d moment) := iidLaw (s.2.2.law.map (fun x => μ s.2.1+F s.1 x)) n

/-- All raw laws compete for width at shape p, while honesty is required
over the whole shape family. Restricting to the included Gaussian law
induces the genuine finite-sample reference radius. -/
theorem raw_radius_lower {d n : ℕ} {S Θ Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (hn : 0<n) (moment : Measure (V d)→Prop) (hGaussian : moment (stdGaussian (V d)))
    (F : S→V d≃L[ℝ] V d) (p : S) (μ : Θ→V d) (target : Θ→Y) (A H : Set Θ) (δ : ℝ≥0∞) :
    Experiment.radius (fun t => physicalReference (μ t) (F p).toContinuousLinearMap n) target A H δ≤
    Experiment.radius (rawModel moment F μ n) (fun s => target s.2.1) {s | s.2.1∈A} {s | s.1=p ∧ s.2.1∈H} δ := by
  obtain ⟨restore,hRest,he⟩ := physical_reconstruction hn (F p)
  let law : RowMember d moment := ⟨stdGaussian (V d),inferInstance,standard_isotropic d,hGaussian⟩
  let embed (t : Θ) : S×Θ×RowMember d moment := (p,t,law)
  unfold Experiment.radius
  apply sInf_le_sInf
  rintro r ⟨κ,hκ,hcov,hwidth⟩
  let _ : IsMarkovKernel κ := hκ
  let _ : IsMarkovKernel restore := hRest
  refine ⟨κ ∘ₖ restore,inferInstance,?_,?_⟩
  · intro t ht
    rw [← Measure.comp_assoc,he]
    exact hcov (embed t) ht
  · intro t ht
    rw [← Measure.comp_assoc,he]
    exact hwidth (embed t) ⟨rfl,ht⟩

end
end ConfidenceBalls.Raw
