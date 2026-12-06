module

public import ConfidenceBalls.RawPhysicalClipping

/-! Known or pilot-supplied geometry in physical coordinates. The
observable clipping rule first changes units using the supplied inverse,
then restores the original coordinates without centering by a true mean. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

def physicalPilotClip {d : ℕ} (P : Measure (V d)) (A : V d≃L[ℝ] V d) (m k N : ℕ) (T L : ℝ) :=
  (pilotClipLaw (P.map A.symm) m k N T L).map A

theorem physical_pilot_compare {d m N : ℕ} (Q : Measure (V d)) [IsProbabilityMeasure Q]
    (hd : 0<d) (hm : 0<m) (hN : 0<N) (k : ℕ) {η q K T L : ℝ}
    (hc : IsotropicRow Q η) (hpoly : PolynomialRow Q q K) (hq : 2≤q)
    (hsize : 16*(1+η)*(d:ℝ)≤m) (hk : 5*L+log (d:ℝ)≤k) {c tail : ℝ≥0∞}
    (H : ∀a : V d, ‖a‖≤1 → ∀E, MeasurableSet E → clippedStatistic Q a T N L E≤c*stdGaussian (V d) E+tail)
    (θ : V d) (A : V d≃L[ℝ] V d) {E : Set (V d)} (hE : MeasurableSet E) :
    physicalPilotClip (Q.map (fun x => θ+A x)) A m k N T L E≤c*physicalReference θ A.toContinuousLinearMap N E+tail+ENNReal.ofReal (exp (-5*L)) := by
  let f (z : V d) := θ+A z
  have hf : Measurable f := measurable_const.add A.continuous.measurable
  have ht : A.symm ∘ f=fun x => A.symm θ+x := by
    funext x;dsimp [f];rw [map_add,A.symm_apply_apply]
  have hP : (Q.map f).map A.symm=Q.map (fun x => A.symm θ+x) := by
    rw [Measure.map_map A.symm.continuous.measurable hf,ht]
  have HH := physical_clipped Q hd hm hN k hc hpoly hq hsize hk H (A.symm θ) (hE.preimage A.continuous.measurable)
  have he : (physicalReference (A.symm θ) (.id ℝ (V d)) N).map A=physicalReference θ A.toContinuousLinearMap N := by
    rw [physicalReference,physicalReference,Measure.map_map A.continuous.measurable (by fun_prop)]
    congr 1;funext x
    change A (A.symm θ+(1/√(N:ℝ)) • x)=θ+(1/√(N:ℝ)) • A x
    rw [map_add,A.apply_symm_apply,map_smul]
  change ((pilotClipLaw ((Q.map f).map A.symm) m k N T L).map A) E≤_
  rw [hP,Measure.map_apply A.continuous.measurable hE,← he,Measure.map_apply A.continuous.measurable hE]
  exact HH

end
end ConfidenceBalls.Raw
