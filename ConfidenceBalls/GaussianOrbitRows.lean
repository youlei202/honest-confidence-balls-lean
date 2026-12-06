module

public import ConfidenceBalls.GaussianOrbitMaximum

/-! Row relabeling preserves the statistical orbit experiment, and adding
known-bias rows can only increase the minimax radius. Both assertions
include arbitrary randomized confidence balls. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι σ ρ X : Type*} [Fintype ι] [Fintype σ] [Fintype ρ] [DecidableEq ι] [MeasurableSpace X]

def reRows (e : σ≃ρ) (M : σ→X) : ρ→X := fun r=>M (e.symm r)

omit [Fintype ρ] [Fintype σ] in
@[fun_prop] theorem measurable_reRows (e : σ≃ρ) : Measurable (reRows (X := X) e) := by
  unfold reRows;fun_prop

theorem reRows_measure (e : σ≃ρ) (P : σ→Measure X) [∀i,IsProbabilityMeasure (P i)] :
    MeasurePreserving (reRows e) (Measure.pi P) (Measure.pi (reRows e P)) := by
  let Q:=reRows e P
  let _ (j : ρ) : IsProbabilityMeasure (Q j):=inferInstanceAs (IsProbabilityMeasure (P (e.symm j)))
  have hp:=measurePreserving_piCongrLeft Q e
  have he : (fun i=>Q (e i))=P:=by funext i;simp [Q,reRows]
  rw [he] at hp
  have hf : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ρ=>X) e)=reRows e := by
    funext x j;simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast,reRows]
  rwa [hf] at hp

omit [Fintype ι] [DecidableEq ι] in
theorem reRows_gram (e : σ≃ρ) (M : Matrix σ ι ℝ) :
    Studies.diagGram (Matrix.of (reRows e M))=Studies.diagGram M := by
  ext i j
  change (∑k:ρ,M (e.symm k) i*M (e.symm k) j)=∑k:σ,M k i*M k j
  exact e.symm.sum_comp (fun k=>M k i*M k j)

def byRow (G : Full ι) (θ : ℝ) (b : ι→ℝ) := observedRow (fun j : Option ι=>j.elim θ b) G

instance (G : Full ι) (θ : ℝ) (b : ι→ℝ) : IsProbabilityMeasure (byRow G θ b) :=
  inferInstanceAs (IsProbabilityMeasure (observedRow _ _))

omit [Fintype ι] [DecidableEq ι] in
theorem row_radius_le (e : σ≃ρ) (row : ℝ→(ι→ℝ)→Measure X) [∀t b,IsProbabilityMeasure (row t b)]
    (B : Matrix ι ι ℝ) (δ : ℝ≥0∞) :
    Experiment.radius (OrbitPadding.law row) Prod.fst Set.univ (OrbitPadding.orbit σ B) δ≤
      Experiment.radius (OrbitPadding.law row) Prod.fst Set.univ (OrbitPadding.orbit ρ B) δ := by
  let U:=LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let f (s : E σ × Matrix σ ι ℝ):=(U s.1,Matrix.of (reRows e s.2))
  let trim (z : E ρ × ℝ≥0∞):=(U.symm z.1,z.2)
  have ht : Measurable trim:= (U.symm.continuous.measurable.comp measurable_fst).prodMk measurable_snd
  have hmap (s : E σ × Matrix σ ι ℝ) : MeasurePreserving (reRows e) (OrbitPadding.law row s) (OrbitPadding.law row (f s)) := by
    let _ (r : σ) : IsProbabilityMeasure (row (s.1 r) (s.2 r)):=inferInstance
    have hh:=reRows_measure e (fun r=>row (s.1 r) (s.2 r))
    exact hh
  have hf (s : E σ × Matrix σ ι ℝ) (a : ℝ≥0∞) :
      trim ⁻¹' Experiment.failure s.1 a=Experiment.failure (f s).1 a := by
    ext z
    change z.2<edist (U.symm z.1) s.1 ∨ a<z.2 ↔ z.2<edist z.1 (U s.1) ∨ a<z.2
    rw [← U.isometry.edist_eq (U.symm z.1) s.1,U.apply_symm_apply]
  apply sInf_le_sInf
  rintro a ⟨k,hk,hcov,hw⟩
  let _:=hk
  let K:=(k.comap (reRows e) (measurable_reRows e)).map trim
  let _ : IsMarkovKernel K:=Kernel.IsMarkovKernel.map _ ht
  have risk (s : E σ × Matrix σ ι ℝ) (cap : ℝ≥0∞) :
      (K ∘ₘ OrbitPadding.law row s) (Experiment.failure s.1 cap)=
      (k ∘ₘ OrbitPadding.law row (f s)) (Experiment.failure (f s).1 cap) := by
    let m:=Experiment.measurable_failure s.1 cap
    let m':=Experiment.measurable_failure (f s).1 cap
    rw [Measure.bind_apply m K.aemeasurable,← (hmap s).map_eq,Measure.bind_apply m' k.aemeasurable,
      lintegral_map (k.measurable_coe m') (measurable_reRows e)]
    apply lintegral_congr;intro x
    rw [show K x=((k.comap (reRows e) (measurable_reRows e)).map trim) x from rfl,Kernel.map_apply' _ ht _ m,
      Kernel.comap_apply',hf]
  exact ⟨K,inferInstance,fun s _=>(risk s ⊤).le.trans (hcov _ trivial),
    fun s hs=>(risk s a).le.trans (hw (f s) ((reRows_gram e s.2).trans hs))⟩

omit [Fintype ι] [DecidableEq ι] in
theorem row_radius_equal (e : σ≃ρ) (row : ℝ→(ι→ℝ)→Measure X) [∀t b,IsProbabilityMeasure (row t b)]
    (B : Matrix ι ι ℝ) (δ : ℝ≥0∞) :
    Experiment.radius (OrbitPadding.law row) Prod.fst Set.univ (OrbitPadding.orbit σ B) δ=
      Experiment.radius (OrbitPadding.law row) Prod.fst Set.univ (OrbitPadding.orbit ρ B) δ :=
  le_antisymm (row_radius_le e row B δ) (row_radius_le e.symm row B δ)

end
end ConfidenceBalls.MultiFace
