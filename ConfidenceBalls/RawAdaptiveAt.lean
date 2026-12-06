module

public import ConfidenceBalls.RawPolynomialKnown
public import ConfidenceBalls.RawStudyPilot

/-! Conditional and unconditional probability comparisons with a pilot
estimated from the same raw iid experiment using disjoint row groups.
The true shape and mean enter only in the probability guarantee. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

def pilotCodeLaw {d : ℕ} (Q : Measure (V (d*3))) (k₀ : Fin d) (β C T L : ℝ) :=
  (pilotLaw (Q.prod Q) (covLength β C T) (covBlocks L)).map (observedCode k₀ β C T L)

instance {d : ℕ} (Q : Measure (V (d*3))) [IsProbabilityMeasure Q] (k₀ : Fin d) (β C T L : ℝ) :
    IsProbabilityMeasure (pilotCodeLaw Q k₀ β C T L) := by
  let _ : IsProbabilityMeasure (pilotLaw (Q.prod Q) (covLength β C T) (covBlocks L)) := by unfold pilotLaw;infer_instance
  exact (Measure.isProbabilityMeasure_map_iff (measurable_observedCode k₀ β C T L).aemeasurable).mpr inferInstance

theorem code_mix {Y : Type*} [MeasurableSpace Y] (pilot : Measure ShapeCode) [IsProbabilityMeasure pilot]
    (M : ShapeCode→Measure Y) (hM : ∀j,IsProbabilityMeasure (M j)) {bad : Set ShapeCode} {δ a : ℝ≥0∞}
    (hbad : pilot bad≤δ) {E : Set Y} (hE : MeasurableSet E) (H : ∀j∉bad,M j E≤a) : pilot.bind M E≤a+δ := by
  have hb : MeasurableSet bad := bad.to_countable.measurableSet
  rw [Measure.bind_apply hE (measurable_of_countable M).aemeasurable]
  calc
    _ ≤ ∫⁻j, a+bad.indicator (fun _ => (1:ℝ≥0∞)) j ∂pilot := by
      apply lintegral_mono
      intro j
      change M j E≤a+bad.indicator (fun _ => (1:ℝ≥0∞)) j
      by_cases hj : j∈bad
      · let _ := hM j
        rw [Set.indicator_of_mem hj]
        exact prob_le_one.trans (le_add_self : (1:ℝ≥0∞)≤a+1)
      · rw [Set.indicator_of_notMem hj,add_zero]
        exact H j hj
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const,lintegral_indicator hb,lintegral_const,setLIntegral_const,measure_univ,mul_one,one_mul]
      exact add_le_add_right hbad _

instance {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P] (A : V d≃L[ℝ] V d) (m k N : ℕ) (T L : ℝ) :
    IsProbabilityMeasure (physicalPilotClip P A m k N T L) := by
  let Q := P.map A.symm
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff A.symm.continuous.measurable.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (pilotLaw Q m k) := by unfold pilotLaw;infer_instance
  let _ : IsProbabilityMeasure (iidLaw Q N) := by unfold iidLaw;infer_instance
  let gg (z : (Fin (2*k+1)→Fin m→V d)×((Fin N→V d)×V d)) := (centerPilot m k z.1,z.2)
  have hgg : Measurable gg := ((measurable_centerPilot (d := d) m k).comp measurable_fst).prodMk measurable_snd
  let _ : IsProbabilityMeasure (pilotClipLaw Q m k N T L) := (Measure.isProbabilityMeasure_map_iff
    ((measurable_clipAverage (d := d) T N L).comp hgg).aemeasurable).mpr inferInstance
  exact (Measure.isProbabilityMeasure_map_iff A.continuous.measurable.aemeasurable).mpr (inferInstance : IsProbabilityMeasure (pilotClipLaw Q m k N T L))

theorem alternate_coordinates {d : ℕ} (Q : Measure (V d)) (θ : V d) (F A : V d≃L[ℝ] V d) :
    (Q.map (A.symm.toContinuousLinearMap.comp F.toContinuousLinearMap)).map (fun x => θ+A x)=Q.map (fun x => θ+F x) := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1;funext x;dsimp;rw [A.apply_symm_apply]

theorem conditional_poly_shape {d n r : ℕ} {η ν K T e L : ℝ} (hη : 0≤η) (hη' : η≤1/2) (hν : 0<ν) (hK : 0≤K)
    (H : ObservedPolynomial d n r L (2*η) ν (2^(2+ν)*K) T e)
    (P : Measure (V d)) [IsProbabilityMeasure P] (hc : IsotropicRow P 0) (hp : PolynomialRow P (2+ν) K)
    (θ : V d) (F A : V d≃L[ℝ] V d) (hshape : RelativeShape F A η) {E : Set (V d)} (hE : MeasurableSet E) :
    physicalPilotClip (P.map (fun x => θ+F x)) A (centerLength d) (centerBlocks d L) (polyMain d n r L) T L E≤
      ENNReal.ofReal (exp e)*physicalReference θ A.toContinuousLinearMap n E+ENNReal.ofReal (exp (-2*L)) := by
  let B := A.symm.toContinuousLinearMap.comp F.toContinuousLinearMap
  have hB := relative_near (relative_reverse hη hη' hshape)
  let _ : IsProbabilityMeasure (P.map B) := (Measure.isProbabilityMeasure_map_iff B.measurable.aemeasurable).mpr inferInstance
  have hc' := isotropic_map P hc B hB
  have hp' := poly_map P (by linarith only [hν]) hK hp B (fun _ hu => near_unit_bound (by linarith only [hη']) hB hu)
  have HH := H (P.map B) hc' hp' θ A E hE
  rwa [alternate_coordinates] at HH

/-- Raw main law, conditional on the actual countable shape code. -/
def polyByCode {d : ℕ} {S : Type*} (design : S→StudyDesign d) (p₀ : S) (Q : Measure (V (d*3)))
    (n r : ℕ) (δ T L : ℝ) (z : ShapeCode) :=
  let p := selectShape p₀ (fun s => (design s).covariance) δ z
  physicalPilotClip Q (design p).factor (centerLength (d*3)) (centerBlocks (d*3) L) (polyMain (d*3) n r L) T L

def adaptivePoly {d : ℕ} {S : Type*} (design : S→StudyDesign d) (p₀ : S) (Q : Measure (V (d*3))) (k₀ : Fin d)
    (n : ℕ) (β C T₀ T L : ℝ) :=
  (pilotCodeLaw Q k₀ β C T₀ L).bind (polyByCode design p₀ Q n (covRows β C T₀ L) (covError β C T₀) T L)

theorem adaptive_poly_at {d n : ℕ} {S : Type*} (design : S→StudyDesign d) (p₀ p : S) (k₀ : Fin d)
    {ν K β T₀ T e L lo top D : ℝ} (hν : 0<ν) (hβ : 0<β) (hβ' : β≤1) (hq : 2+2*β≤2+ν)
    (hK : 0≤K) (hT₀ : 0<T₀) (hlo : 0<lo) (htop : 0≤top) (hD : 0≤D) (hL : 0<L) (hd : ((d*3:ℕ):ℝ)≤D*L)
    (hl : ∀u : Fin 3→ℝ,lo*(∑i,u i^2)≤quadratic (design p).covariance u)
    (hu : ∀u : Fin 3→ℝ,quadratic (design p).covariance u≤top*(∑i,u i^2))
    (P : Measure (V (d*3))) [IsProbabilityMeasure P] (hc : IsotropicRow P 0) (hp : PolynomialRow P (2+ν) K) (m : V (d*3)) :
    let C := (2*(top+1))^(2+ν)*K
    let r := covRows β C T₀ L
    let η := 12*covError β C T₀/lo
    η≤1/2 → ObservedPolynomial (d*3) n r L (2*η) ν (2^(2+ν)*K) T e →
    ∀ E, MeasurableSet E → adaptivePoly design p₀ (P.map (fun x => m+(design p).factor x)) k₀ n β C T₀ T L E≤
      ENNReal.ofReal (exp (e+shapeCost D*L*η))*physicalReference m (design p).factor.toContinuousLinearMap n E+
        ENNReal.ofReal (exp (e+2*(d*3:ℕ)*η-5*L))+ENNReal.ofReal (exp (-2*L))+ENNReal.ofReal (exp (-5*L)) := by
  let C := (2*(top+1))^(2+ν)*K
  let δ := covError β C T₀
  let η := 12*δ/lo
  let F := (design p).factor
  let Q := P.map (fun x => m+F x)
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let r := covRows β C T₀ L
  let pilot := pilotCodeLaw Q k₀ β C T₀ L
  let picked z := selectShape p₀ (fun s => (design s).covariance) δ z
  let A (z : ShapeCode) := (design (picked z)).factor
  let bad := {z : ShapeCode | ¬RelativeShape F (A z) η}
  have HH := good_study_pilot (L := L) design p₀ p k₀ P m hβ hβ' hq hK hT₀ hc hp hlo htop hl hu
  have hb : pilot bad≤ENNReal.ofReal (exp (-5*L)) := by
    change (pilotCodeLaw Q k₀ β C T₀ L) bad≤_
    rw [pilotCodeLaw,Measure.map_apply (measurable_observedCode ..) bad.to_countable.measurableSet]
    exact HH
  have hC : 0≤C := by dsimp [C];positivity
  have hη : 0≤η := by dsimp [η,δ,covError];have := covConstant_nonneg β hC;positivity
  dsimp only
  intro hη' H E hE
  change pilot.bind (polyByCode design p₀ Q n r δ T L) E≤_
  apply code_mix pilot _ (fun j => (inferInstance : IsProbabilityMeasure (physicalPilotClip Q (A j) _ _ _ _ _))) hb hE
  intro j hj
  have hj' : RelativeShape F (A j) η := Classical.not_not.mp hj
  have H' := conditional_poly_shape hη hη' hν hK H P hc hp m F (A j) hj' hE
  have HG := compare_factor_reference hj' hD hL hd hη hη' m n hE
  apply H'.trans (add_le_add_left ((mul_le_mul_right HG _).trans ?_) _)
  rw [mul_add,← mul_assoc,← ENNReal.ofReal_mul (exp_nonneg _),← ENNReal.ofReal_mul (exp_nonneg _),← exp_add,← exp_add]
  apply le_of_eq
  congr 3
  ring

end
end ConfidenceBalls.Raw
