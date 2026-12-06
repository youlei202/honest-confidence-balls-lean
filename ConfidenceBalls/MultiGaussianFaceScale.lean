module

public import ConfidenceBalls.MultiGaussianFaceLimit

/-! Exact statistical rescaling restores row covariance Γ/n and physical
radii. It also permits a different sample precision at each dimension. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

theorem scale_row {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (m : ι→ℝ) (c : ℝ) :
    MeasurePreserving (fun x : ι→ℝ=>c • x) (observedRow m G) (observedRow (c • m) (c^2 • G)) := by
  let A:=c • (1 : Matrix ι ι ℝ)
  have he : A*G*Aᵀ=c^2 • G := by simp [A,smul_smul,pow_two]
  have hw (x : E ι) : mat A x= c • x := by rw [mat_apply];simp only [A,Matrix.smul_mulVec,Matrix.one_mulVec];rfl
  have hm:=linear_image A hG (WithLp.toLp 2 m)
  rw [he,hw] at hm
  refine ⟨by fun_prop,?_⟩
  rw [observedRow,observedRow,Measure.map_map (by fun_prop) (by fun_prop)]
  have he' : WithLp.toLp 2 (c • m)=c • WithLp.toLp 2 m := rfl
  rw [he',← hm.map_eq,Measure.map_map (by fun_prop) hm.measurable]
  congr 1;funext x;dsimp only [Function.comp_apply];rw [hw];rfl

def scaledState (c : ℝ) (s : State σ ι) : State σ ι := (c • s.1,c • s.2)

omit [DecidableEq σ] in
theorem scale_model {G : Full ι} (hG : G.PosSemidef) (s : State σ ι) (c : ℝ) :
    MeasurePreserving (fun X : Data σ ι=>c • X) (model G s) (model (c^2 • G) (scaledState c s)) := by
  have he (r : σ) : mean (scaledState c s).1 (scaledState c s).2 r=c • mean s.1 s.2 r := by
    funext j;cases j <;>rfl
  unfold model observed
  simp_rw [he]
  exact measurePreserving_pi _ _ (fun r=>scale_row hG (mean s.1 s.2 r) c)

def scaleReport (c : ℝ) (z : E σ × ℝ≥0∞) := (c • z.1,ENNReal.ofReal c*z.2)

omit [DecidableEq σ] in
@[fun_prop] theorem measurable_scaleReport (c : ℝ) : Measurable (@scaleReport σ _ c) := by
  unfold scaleReport;fun_prop

omit [DecidableEq σ] in
theorem scale_failure {c : ℝ} (hc : 0<c) (θ : E σ) (r : ℝ≥0∞) :
    scaleReport c ⁻¹' Experiment.failure (c • θ) (ENNReal.ofReal c*r)=Experiment.failure θ r := by
  ext z
  change ENNReal.ofReal c*z.2 < edist (c • z.1) (c • θ) ∨ ENNReal.ofReal c*r<ENNReal.ofReal c*z.2 ↔ _
  have hh : edist (c • z.1) (c • θ)=ENNReal.ofReal c*edist z.1 θ := by
    rw [edist_dist,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc,ENNReal.ofReal_mul hc.le,
      edist_dist,dist_eq_norm]
  rw [hh]
  simp only [ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top]
  rfl

def scaledKernel (c : ℝ) (K : Experiment.Rule (Data σ ι) (E σ)) : Experiment.Rule (Data σ ι) (E σ) :=
  (K.comap (fun X=>c⁻¹ • X) (by fun_prop)).map (scaleReport c)

instance (c : ℝ) (K : Experiment.Rule (Data σ ι) (E σ)) [IsMarkovKernel K] : IsMarkovKernel (scaledKernel c K) :=
  Kernel.IsMarkovKernel.map _ (measurable_scaleReport c)

omit [DecidableEq σ] in
theorem scale_risk {G : Full ι} (hG : G.PosSemidef) {c : ℝ} (hc : 0<c) (K : Experiment.Rule (Data σ ι) (E σ))
    (s : State σ ι) (r : ℝ≥0∞) :
    (scaledKernel c K ∘ₘ model (c^2 • G) (scaledState c s)) (Experiment.failure (c • s.1) (ENNReal.ofReal c*r)) =
      (K ∘ₘ model G s) (Experiment.failure s.1 r) := by
  let B:=Experiment.failure (c • s.1) (ENNReal.ofReal c*r)
  have hB : MeasurableSet B := Experiment.measurable_failure _ _
  rw [← (scale_model hG s c).map_eq,Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map ((scaledKernel c K).measurable_coe hB) (by fun_prop),
    Measure.bind_apply (Experiment.measurable_failure _ _) K.aemeasurable]
  apply lintegral_congr
  intro X
  rw [scaledKernel,Kernel.map_apply' _ (measurable_scaleReport _) _ hB,Kernel.comap_apply',smul_smul,inv_mul_cancel₀ hc.ne',one_smul,scale_failure hc]

omit [DecidableEq σ] in
theorem scale_valid {G : Full ι} (hG : G.PosSemidef) {c : ℝ} (hc : 0<c)
    (K : Experiment.Rule (Data σ ι) (E σ)) (A : Set (State σ ι)) (r δ : ℝ≥0∞)
    (hA : ∀ s∈A,scaledState c⁻¹ s∈A) (h : Experiment.valid (model G) Prod.fst K A r δ) :
    Experiment.valid (model (c^2 • G)) Prod.fst (scaledKernel c K) A (ENNReal.ofReal c*r) δ := by
  intro s hs
  have hbase:=h (scaledState c⁻¹ s) (hA s hs)
  rw [← scale_risk hG hc] at hbase
  have he : scaledState c (scaledState c⁻¹ s)=s := by simp [scaledState,smul_smul,hc.ne']
  have ht : c • (scaledState c⁻¹ s).1=s.1 := by simp [scaledState,smul_smul,hc.ne']
  simpa only [he,ht] using hbase

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
theorem scale_nominal (c : ℝ) (J : Finset ι) (s : State σ ι) (hs : s∈nominal J) : scaledState c s∈nominal J := by
  intro r j hj
  change c*s.2 r j=0
  rw [hs r j hj,mul_zero]

end
end ConfidenceBalls.MultiFace
