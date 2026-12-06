module

public import ConfidenceBalls.TraceCovariance

/-! Exact removal of studies whose means are unrestricted on every retained
coverage face and on the nominal face. Independent residual noise gives a
parameter-free reconstruction at one admissible choice of the nuisance mean. -/

@[expose] public section

namespace ConfidenceBalls.DiscardedStudies

open MeasureTheory ProbabilityTheory Set Matrix TraceGaussian TraceCovariance
open scoped ENNReal

noncomputable section

section Regression

variable {State X Y V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable [AddGroup Y] [MeasurableAdd₂ Y] [PseudoMetricSpace V] [MeasurableSpace V]

def regression (P : State → Measure X) (ν : Measure Y) (f : X → Y) (a : State → Y) (s : State × Y) :
    Measure (X × Y) :=
  ((P s.1).prod ν).map (fun z : X × Y => (z.1,f z.1+(s.2-a s.1+z.2)))

/-- The extra observation has an arbitrary residual location. Its error may
depend on the retained observation through any known measurable regression.
Honesty and joint width impose both inequalities for every nuisance location. -/
theorem feasible_iff (P : State → Measure X) [∀ s, IsProbabilityMeasure (P s)]
    (ν : Measure Y) [IsProbabilityMeasure ν] (f : X → Y) (hf : Measurable f)
    (a : State → Y) (target : State → V) (A J : Set State) (r δ : ℝ≥0∞) :
    Experiment.feasible (regression P ν f a) (target ∘ Prod.fst) (Prod.fst ⁻¹' A) (Prod.fst ⁻¹' J) r δ ↔
      Experiment.feasible P target A J r δ := by
  let restore := Kernel.deterministic (fun z : X × Y => (z.1,f z.1+z.2))
    (measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)) ∘ₖ
      (Kernel.id ×ₖ Kernel.const X ν)
  have reproduce (s : State) : restore ∘ₘ P s=regression P ν f a (s,a s) := by
    dsimp only [restore]
    rw [← Measure.comp_assoc,Measure.deterministic_comp_eq_map,← Measure.compProd_eq_comp_prod,Measure.compProd_const]
    simp [regression]
  constructor
  · rintro ⟨k,hk,hcov,hw⟩
    let _ := hk
    refine ⟨k ∘ₖ restore,inferInstance,?_,?_⟩
    · intro s hs
      rw [← Measure.comp_assoc,reproduce]
      exact hcov (s,a s) hs
    · intro s hs
      rw [← Measure.comp_assoc,reproduce]
      exact hw (s,a s) hs
  · intro h
    let proj : Kernel (X × Y) X := Kernel.deterministic (Prod.fst : X × Y → X) measurable_fst
    apply Sufficiency.feasible_of_simulation (fun s : State × Y => P s.1) _ proj _ _ _ _
    · obtain ⟨k,hk,hcov,hw⟩ := h
      exact ⟨k,hk,fun s hs => hcov s.1 hs,fun s hs => hw s.1 hs⟩
    · intro s
      rw [show proj=Kernel.deterministic Prod.fst measurable_fst from rfl,Measure.deterministic_comp_eq_map,
        regression,Measure.map_map measurable_fst (by fun_prop)]
      exact (measurePreserving_fst (μ := P s.1) (ν := ν)).map_eq

theorem radius_eq (P : State → Measure X) [∀ s, IsProbabilityMeasure (P s)]
    (ν : Measure Y) [IsProbabilityMeasure ν] (f : X → Y) (hf : Measurable f)
    (a : State → Y) (target : State → V) (A J : Set State) (δ : ℝ≥0∞) :
    Experiment.radius (regression P ν f a) (target ∘ Prod.fst) (Prod.fst ⁻¹' A) (Prod.fst ⁻¹' J) δ =
      Experiment.radius P target A J δ := by
  unfold Experiment.radius
  apply congrArg sInf
  ext r
  exact feasible_iff P ν f hf a target A J r δ

end Regression

section Gaussian

variable {ι κ State V : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable [PseudoMetricSpace V] [MeasurableSpace V]

private theorem lower_regression_map (R : Matrix κ ι ℝ) (z : E ι × E κ) :
    mat (fromBlocks (1:Matrix ι ι ℝ) 0 R (1:Matrix κ κ ℝ)) (pack z) =
      pack (z.1,mat R z.1+z.2) := by
  apply WithLp.ofLp_injective
  change _ *ᵥ _=_
  rw [fromBlocks_mulVec]
  simp [pack,mat_apply,Function.comp_def]
  rfl

theorem packed_gaussian (m : State → E ι) {G : Matrix ι ι ℝ} {D : Matrix κ κ ℝ}
    (hG : G.PosSemidef) (hD : D.PosSemidef) (R : Matrix κ ι ℝ) (s : State × E κ) :
    MeasurePreserving pack
      (regression (fun t => multivariateGaussian (m t) G) (multivariateGaussian 0 D)
        (mat R) (fun t => mat R (m t)) s)
      (multivariateGaussian (pack (m s.1,s.2))
        (fromBlocks G (G*Rᵀ) (R*G) (R*G*Rᵀ+D))) := by
  let M := fromBlocks (1:Matrix ι ι ℝ) 0 R (1:Matrix κ κ ℝ)
  let a := s.2-mat R (m s.1)
  have shift : MeasurePreserving (fun z : E ι × E κ => (z.1,a+z.2))
      ((multivariateGaussian (m s.1) G).prod (multivariateGaussian 0 D))
      ((multivariateGaussian (m s.1) G).prod (multivariateGaussian a D)) :=
    (MeasurePreserving.id _).prod (by simpa using translate (0:E κ) a D)
  have hc := ((linear_image M (diag_psd hG hD) (pack (m s.1,a))).comp
    (independent_coordinates hG hD (m s.1) a)).comp shift
  have hm : mat M (pack (m s.1,a))=pack (m s.1,s.2) := by simp [M,lower_regression_map,a]
  have hcov : M * fromBlocks G 0 0 D * Mᵀ=fromBlocks G (G*Rᵀ) (R*G) (R*G*Rᵀ+D) := by
    simp [M,fromBlocks_transpose,fromBlocks_multiply]
  rw [hm,hcov] at hc
  refine ⟨measurable_pack,?_⟩
  rw [regression,Measure.map_map measurable_pack (by fun_prop)]
  convert hc.map_eq using 2
  funext z
  exact (lower_regression_map R (z.1,a+z.2)).symm

/-- Exact finite-sample reduction with arbitrary residual and retained
covariance, arbitrary target, and any retained honesty and width families. -/
theorem gaussian_radius (m : State → E ι) {G : Matrix ι ι ℝ} {D : Matrix κ κ ℝ}
    (hG : G.PosSemidef) (hD : D.PosSemidef) (R : Matrix κ ι ℝ)
    (target : State → V) (A J : Set State) (δ : ℝ≥0∞) :
    Experiment.radius (fun s : State × E κ => multivariateGaussian (pack (m s.1,s.2))
      (fromBlocks G (G*Rᵀ) (R*G) (R*G*Rᵀ+D))) (target ∘ Prod.fst) (Prod.fst ⁻¹' A) (Prod.fst ⁻¹' J) δ =
      Experiment.radius (fun t => multivariateGaussian (m t) G) target A J δ := by
  rw [← radius_eq (fun t => multivariateGaussian (m t) G) (multivariateGaussian 0 D)
    (mat R) (mat R).measurable (fun t => mat R (m t))]
  symm
  apply Sufficiency.radius_eq _ _ (Kernel.deterministic pack measurable_pack)
    (Kernel.deterministic unpack measurable_unpack)
  · intro s
    rw [Measure.deterministic_comp_eq_map]
    exact (packed_gaussian m hG hD R s).map_eq
  · intro s
    rw [Measure.deterministic_comp_eq_map,← (packed_gaussian m hG hD R s).map_eq,
      Measure.map_map measurable_unpack measurable_pack]
    simp [Function.comp_def]

/-- With positive-definite retained covariance, this covers every possible
cross-covariance in a positive-semidefinite joint Gaussian experiment. -/
theorem gaussian_blocks (m : State → E ι) {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (U : Matrix ι κ ℝ) (H : Matrix κ κ ℝ) (hJ : (fromBlocks G U Uᵀ H).PosSemidef)
    (target : State → V) (A J : Set State) (δ : ℝ≥0∞) :
    Experiment.radius (fun s : State × E κ => multivariateGaussian (pack (m s.1,s.2))
      (fromBlocks G U Uᵀ H)) (target ∘ Prod.fst) (Prod.fst ⁻¹' A) (Prod.fst ⁻¹' J) δ =
      Experiment.radius (fun t => multivariateGaussian (m t) G) target A J δ := by
  let _ : Invertible G := hG.isUnit.invertible
  let R := Uᵀ*G⁻¹
  let D := H-Uᵀ*G⁻¹*U
  have hD : D.PosSemidef := (Matrix.PosDef.fromBlocks₁₁ U H hG).mp (by simpa using hJ)
  have hdet := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have hg : Gᵀ=G := by simpa using hG.isHermitian.eq
  have h1 : R*G=Uᵀ := by simp [R,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hdet]
  have h2 : G*Rᵀ=U := by simpa [hg] using (congrArg Matrix.transpose h1)
  have h3 : R*G*Rᵀ+D=H := by rw [Matrix.mul_assoc,h2]; dsimp [D,R]; abel
  have h4 : Uᵀ*Rᵀ+D=H := by rwa [h1] at h3
  simpa only [h1,h2,h4] using gaussian_radius m hG.posSemidef hD R target A J δ

end Gaussian

end
end ConfidenceBalls.DiscardedStudies
