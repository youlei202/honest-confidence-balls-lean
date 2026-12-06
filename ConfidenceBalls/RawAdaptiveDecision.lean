module

public import ConfidenceBalls.RawAdaptiveAt
public import ConfidenceBalls.RawExponentialTotal

/-! A code-specific confidence-ball rule may retain the pilot and use its
own independent seed. The good-pilot probability and the conditional
comparisons refer to the actual raw experiment. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

def codeKernel {Y : Type*} [MeasurableSpace Y] (M : ShapeCode→Measure Y) : Kernel ShapeCode Y :=
  ⟨M,measurable_of_countable _⟩

instance {d : ℕ} (m : V d) (A : V d→L[ℝ] V d) (n : ℕ) :
    IsProbabilityMeasure (physicalReference m A n) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

instance {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] (A : V d→L[ℝ] V d) (n : ℕ) (L : ℝ) :
    IsProbabilityMeasure (observedMean P A n L) := by
  let _ : IsProbabilityMeasure (iidLaw P n) := by unfold iidLaw;infer_instance
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

structure PilotComparison {d : ℕ} (pilot : Measure ShapeCode) (M : ShapeCode→Measure (V d)) (θ : V d)
    (F : V d≃L[ℝ] V d) (A : ShapeCode→V d≃L[ℝ] V d) (n : ℕ) (L η e : ℝ) : Prop where
  bad : pilot {z | ¬RelativeShape F (A z) η}≤ENNReal.ofReal (exp (-5*L))
  cond : ∀z,RelativeShape F (A z) η → ∀E,MeasurableSet E →
    M z E≤ENNReal.ofReal (exp e)*physicalReference θ (A z).toContinuousLinearMap n E+ENNReal.ofReal (exp (-2*L))

theorem PilotComparison.test {d n : ℕ} {pilot : Measure ShapeCode} [IsProbabilityMeasure pilot] {M : ShapeCode→Measure (V d)}
    {θ : V d} {F : V d≃L[ℝ] V d} {A : ShapeCode→V d≃L[ℝ] V d} {L η e : ℝ}
    (h : PilotComparison pilot M θ F A n L η e) (hM : ∀z,IsProbabilityMeasure (M z))
    {Seed : Type*} [MeasurableSpace Seed] (seed : Measure Seed) [IsProbabilityMeasure seed]
    {failure : Set (ShapeCode×(Seed×V d))} (hf : MeasurableSet failure) {δ : ℝ≥0∞}
    (hcal : ∀ z, RelativeShape F (A z) η →
      (seed.prod (physicalReference θ (A z).toContinuousLinearMap n)) (Prod.mk z ⁻¹' failure)≤δ) :
    (pilot ⊗ₘ codeKernel (fun z => seed.prod (M z))) failure≤
      ENNReal.ofReal (exp e)*δ+ENNReal.ofReal (exp (-2*L))+ENNReal.ofReal (exp (-5*L)) := by
  let G := {z : ShapeCode | RelativeShape F (A z) η}
  let κ := codeKernel (fun z => seed.prod (M z))
  let ref := codeKernel (fun z => seed.prod (physicalReference θ (A z).toContinuousLinearMap n))
  let _ : IsMarkovKernel κ := ⟨fun z => by let := hM z;exact (inferInstance : IsProbabilityMeasure (seed.prod (M z)))⟩
  apply Transfer.pilot_failure_budget pilot κ ref G.to_countable.measurableSet hf _ _ _ _ h.bad _ hcal
  intro z hz E hE
  let _ := hM z
  exact Transfer.transfer_independent_seed seed (M z) (physicalReference θ (A z).toContinuousLinearMap n) _ _ (h.cond z hz) hE

theorem PilotComparison.marginal {d n : ℕ} {pilot : Measure ShapeCode} [IsProbabilityMeasure pilot] {M : ShapeCode→Measure (V d)}
    {θ : V d} {F : V d≃L[ℝ] V d} {A : ShapeCode→V d≃L[ℝ] V d} {L η e D : ℝ}
    (h : PilotComparison pilot M θ F A n L η e) (hM : ∀z,IsProbabilityMeasure (M z))
    (hD : 0≤D) (hL : 0<L) (hd : (d:ℝ)≤D*L) (hη : 0≤η) (hη' : η≤1/2)
    {E : Set (V d)} (hE : MeasurableSet E) :
    pilot.bind M E≤ENNReal.ofReal (exp (e+shapeCost D*L*η))*physicalReference θ F.toContinuousLinearMap n E+
      ENNReal.ofReal (exp (e+2*d*η-5*L))+ENNReal.ofReal (exp (-2*L))+ENNReal.ofReal (exp (-5*L)) := by
  apply code_mix pilot M hM h.bad hE
  intro z hz
  have hh : RelativeShape F (A z) η := Classical.not_not.mp hz
  have HH := compare_factor_reference hh hD hL hd hη hη' θ n hE
  apply (h.cond z hh E hE).trans (add_le_add_left ((mul_le_mul_right HH _).trans ?_) _)
  rw [mul_add,← mul_assoc,← ENNReal.ofReal_mul (exp_nonneg _),← ENNReal.ofReal_mul (exp_nonneg _),← exp_add,← exp_add]
  apply le_of_eq
  congr 3
  ring

def selectedFactor {d : ℕ} {S : Type*} (design : S→StudyDesign d) (p₀ : S) (δ : ℝ) (z : ShapeCode) :=
  (design (selectShape p₀ (fun s => (design s).covariance) δ z)).factor

theorem pilot_code_bad {d : ℕ} {S : Type*} (design : S→StudyDesign d) (p₀ p : S) (k₀ : Fin d)
    (P : Measure (V (d*3))) [IsProbabilityMeasure P] (m : V (d*3)) {q K β T L lo top : ℝ}
    (hβ : 0<β) (hβ' : β≤1) (hq : 2+2*β≤q) (hK : 0≤K) (hT : 0<T)
    (hc : IsotropicRow P 0) (hp : PolynomialRow P q K) (hlo : 0<lo) (htop : 0≤top)
    (hl : ∀u : Fin 3→ℝ,lo*(∑i,u i^2)≤quadratic (design p).covariance u)
    (hu : ∀u : Fin 3→ℝ,quadratic (design p).covariance u≤top*(∑i,u i^2)) :
    let C := (2*(top+1))^q*K
    let δ := covError β C T
    let Q := P.map (fun x => m+(design p).factor x)
    pilotCodeLaw Q k₀ β C T L {z | ¬RelativeShape (design p).factor (selectedFactor design p₀ δ z) (12*δ/lo)}≤ENNReal.ofReal (exp (-5*L)) := by
  dsimp only
  rw [pilotCodeLaw,Measure.map_apply (measurable_observedCode ..) (Set.to_countable _).measurableSet]
  exact good_study_pilot design p₀ p k₀ P m hβ hβ' hq hK hT hc hp hlo htop hl hu

def expByCode {d : ℕ} {S : Type*} (design : S→StudyDesign d) (p₀ : S) (Q : Measure (V (d*3))) (n r : ℕ) (δ L : ℝ) (z : ShapeCode) :=
  observedMean Q (selectedFactor design p₀ δ z).toContinuousLinearMap (n-r) L

theorem conditional_exp_shape {d n r : ℕ} {η K e L : ℝ} (hη : 0≤η) (hη' : η≤1/2)
    (H : ObservedExponential d n r L (2*η) (K*2) e)
    (P : Measure (V d)) [IsProbabilityMeasure P] (hc : IsotropicRow P 0) (hp : ExponentialRow P K)
    (θ : V d) (F A : V d≃L[ℝ] V d) (hshape : RelativeShape F A η) {E : Set (V d)} (hE : MeasurableSet E) :
    observedMean (P.map (fun x => θ+F x)) A.toContinuousLinearMap (n-r) L E≤
      ENNReal.ofReal (exp e)*physicalReference θ A.toContinuousLinearMap n E+ENNReal.ofReal (exp (-2*L)) := by
  let B := A.symm.toContinuousLinearMap.comp F.toContinuousLinearMap
  have hB := relative_near (relative_reverse hη hη' hshape)
  let _ : IsProbabilityMeasure (P.map B) := (Measure.isProbabilityMeasure_map_iff B.measurable.aemeasurable).mpr inferInstance
  have hc' := isotropic_map P hc B hB
  have hp' := exponential_map P (by norm_num : (0:ℝ)<2) hp B (fun _ hu => near_unit_bound (by linarith only [hη']) hB hu)
  have HH := H (P.map B) hc' hp' θ A.toContinuousLinearMap E hE
  have he : (P.map B).map (fun x => θ+A.toContinuousLinearMap x)=P.map (fun x => θ+F x) := alternate_coordinates P θ F A
  rwa [he] at HH

end
end ConfidenceBalls.Raw
