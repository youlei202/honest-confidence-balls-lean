module

public import ConfidenceBalls.RawRegistryCoordinates
public import ConfidenceBalls.GaussianRegistryNestedRaw

/-! Exact statistical transport between both forms of the Gaussian
reference, and iid lower bounds at each true covariance for arbitrary
coverage and accuracy sets. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def vectorRule {d : ℕ} (K : Experiment.Rule (Data (Fin d) (Fin 2)) (V d)) :=
  K.comap decode measurable_decode

instance {d : ℕ} (K : Experiment.Rule (Data (Fin d) (Fin 2)) (V d)) [IsMarkovKernel K] : IsMarkovKernel (vectorRule K) :=
  inferInstanceAs (IsMarkovKernel (Kernel.comap _ _ _))

theorem vector_valid {d n : ℕ} (hn : 0<n) (p : StudyDesign d) (hp : (block p).PosSemidef)
    (K : Experiment.Rule (Data (Fin d) (Fin 2)) (V d)) (A : Set (State (Fin d) (Fin 2))) (r δ : ℝ≥0∞)
    (h : Experiment.valid (original ((n:ℝ)⁻¹•block p)) Prod.fst K A r δ) :
    Experiment.valid (fun t=>physicalReference (meanVector t) p.factor.toContinuousLinearMap n) Prod.fst (vectorRule K) A r δ := by
  intro t ht
  have hh:=h t ht
  have hm:=physical_decode hn p hp t
  rw [← hm.map_eq,Measure.bind_apply (Experiment.measurable_failure _ _) K.aemeasurable,
    lintegral_map (K.measurable_coe (Experiment.measurable_failure _ _)) hm.measurable] at hh
  rw [Measure.bind_apply (Experiment.measurable_failure _ _) (vectorRule K).aemeasurable]
  exact hh

theorem radius_reference {d n : ℕ} (hn : 0<n) (p : StudyDesign d) (hp : (block p).PosSemidef)
    (A H : Set (State (Fin d) (Fin 2))) (δ : ℝ≥0∞) :
    Experiment.radius (fun t=>physicalReference (meanVector t) p.factor.toContinuousLinearMap n) Prod.fst A H δ=
      Experiment.radius (original ((n:ℝ)⁻¹•block p)) Prod.fst A H δ := by
  unfold Experiment.radius;apply congrArg sInf;ext r
  constructor
  · apply Sufficiency.feasible_of_simulation _ _ (Kernel.deterministic encode measurable_encode)
    intro t;rw [Measure.deterministic_comp_eq_map];exact (physical_reference hn p hp t).map_eq
  · apply Sufficiency.feasible_of_simulation _ _ (Kernel.deterministic decode measurable_decode)
    intro t;rw [Measure.deterministic_comp_eq_map];exact (physical_decode hn p hp t).map_eq

abbrev Model {d : ℕ} (family : Set (StudyDesign d)) (n : ℕ) (moment : Measure (V (d*3))→Prop) :=
  rawModel moment (fun p : family=>p.val.factor) (@meanVector d) n

abbrev RawState {d : ℕ} (family : Set (StudyDesign d)) (moment : Measure (V (d*3))→Prop) :=
  family × State (Fin d) (Fin 2) × RowMember (d*3) moment

def iidRadius {d : ℕ} (family : Set (StudyDesign d)) (p : family) (n : ℕ) (moment : Measure (V (d*3))→Prop)
    (A H : Set (State (Fin d) (Fin 2))) (δ : ℝ≥0∞) :=
  Experiment.radius (Model family n moment) (fun s=>s.2.1.1) {s | s.2.1∈A} {s | s.1=p ∧ s.2.1∈H} δ

theorem iid_lower {d n : ℕ} (hn : 0<n) (family : Set (StudyDesign d)) (p : family) (hp : (block p.val).PosSemidef)
    (moment : Measure (V (d*3))→Prop) (hG : moment (stdGaussian (V (d*3)))) (A H : Set (State (Fin d) (Fin 2))) (δ : ℝ≥0∞) :
    Experiment.radius (original ((n:ℝ)⁻¹•block p.val)) Prod.fst A H δ ≤ iidRadius family p n moment A H δ := by
  rw [← radius_reference hn p.val hp]
  exact raw_radius_lower (Θ:=State (Fin d) (Fin 2)) (Y:=V d) hn moment hG (fun q : family=>q.val.factor) p (@meanVector d) Prod.fst A H δ

/-- All bands of a Gaussian rule transfer jointly to one iid procedure
when the covariance is known. Arbitrary standardized row laws compete. -/
theorem fixed_transfer {d n : ℕ} (hn : 0<n) (moment : Measure (V (d*3))→Prop) {lo top η L l : ℝ}
    (h : OriginalBands.{0,0} d n moment lo top η L l) (family : Set (StudyDesign d)) (p₀ : family)
    (hshape : ∀p : family,BoundedStudy p.val lo top) {Γ : Full (Fin 2)} (hΓ : Γ.PosSemidef) (hsame : ∀p : family,block p.val=Γ)
    (A : Set (State (Fin d) (Fin 2))) (K : Experiment.Rule (Data (Fin d) (Fin 2)) (V d)) (hK : IsMarkovKernel K)
    (hcov : Experiment.valid (original ((n:ℝ)⁻¹•Γ)) Prod.fst K A ⊤ (SingleLower.ee (-l))) :
    ∃ k : Experiment.Rule (Fin n→V (d*3)) (V d),IsMarkovKernel k ∧
      Experiment.valid (Model family n moment) (fun s=>s.2.1.1) k {s | s.2.1∈A} ⊤ (SingleLower.ee (-L)) ∧
      ∀ p : family,∀ (H : Set (State (Fin d) (Fin 2))) (r : ℝ≥0∞),
        Experiment.valid (original ((n:ℝ)⁻¹•Γ)) Prod.fst K H r (SingleLower.ee (-l)) →
        Experiment.valid (Model family n moment) (fun s=>s.2.1.1) k {s | s.1=p ∧ s.2.1∈H} r (SingleLower.ee (-L)) := by
  let I:={z : Set (State (Fin d) (Fin 2)) × ℝ≥0∞ // Experiment.valid (original ((n:ℝ)⁻¹•Γ)) Prod.fst K z.1 z.2 (SingleLower.ee (-l))}
  let H (_ : family) (i : I):=i.1.1
  let r (_ : family) (i : I):=i.1.2
  have hg : GaussianBands family n meanVector Prod.fst A H r η l := by
    intro q
    have hc : (block q.val).PosSemidef:=hsame q ▸ hΓ
    refine ⟨vectorRule K,inferInstance,vector_valid hn _ hc K A _ _ (by rwa [hsame q]),?_⟩
    intro p _ i
    exact vector_valid hn _ hc K _ _ _ (by rw [hsame q];exact i.2)
  obtain ⟨k,hk,hA,hH⟩:=h family p₀ hshape _ I meanVector Prod.fst A H r hg
  exact ⟨k,hk,hA,fun p S a hs=>hH p ⟨(S,a),hs⟩⟩

end
end ConfidenceBalls.Raw.Registry
