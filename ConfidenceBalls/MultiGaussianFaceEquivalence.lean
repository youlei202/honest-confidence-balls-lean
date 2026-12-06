module

public import ConfidenceBalls.MultiGaussianFaceDiscard
public import ConfidenceBalls.Sufficiency

/-! Exact finite-sample minimax equivalences between raw studies,
differences, and the standardized Gaussian experiment. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

def rawData (x : Data σ ι) (r : σ) (i : Option ι) :=
  i.elim (x r none) (fun j=>x r none+x r (some j))

omit [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ] in
@[fun_prop] theorem measurable_rawData : Measurable (@rawData ι σ) := by
  apply Measurable.of_eval;intro r;apply Measurable.of_eval;intro i
  cases i <;>simp only [rawData,Option.elim_none,Option.elim_some] <;>fun_prop

omit [Fintype σ] [DecidableEq σ] in
theorem recover_raw (X : Data σ ι) : rawData (color (delta ι) X)=X := by
  funext r i
  have he:=delta_action (X r)
  cases i with
  | none=>exact congrFun he none
  | some j=>
    change (delta ι *ᵥ X r) none+(delta ι *ᵥ X r) (some j)=_
    rw [he];simp [diffVec]

omit [DecidableEq σ] in
theorem raw_model {G : Full ι} (hG : G.PosSemidef) (s : State σ ι) :
    MeasurePreserving rawData (model (diffCov G) s) (original G s) := by
  have hh:=difference_model hG s
  refine ⟨measurable_rawData,?_⟩
  rw [← hh.map_eq,Measure.map_map measurable_rawData hh.measurable,
    show (rawData ∘ color (delta ι) : Data σ ι→_)=id from funext recover_raw,Measure.map_id]

omit [DecidableEq σ] in
theorem raw_feasible {G : Full ι} (hG : G.PosSemidef) (A J : Set (State σ ι)) (r δ : ℝ≥0∞) :
    Experiment.feasible (original G) Prod.fst A J r δ ↔ Experiment.feasible (model (diffCov G)) Prod.fst A J r δ := by
  constructor
  · apply Sufficiency.feasible_of_simulation _ _ (Kernel.deterministic rawData measurable_rawData)
    intro s;rw [Measure.deterministic_comp_eq_map];exact (raw_model hG s).map_eq
  · apply Sufficiency.feasible_of_simulation _ _ (Kernel.deterministic (color (delta ι)) (measurable_color _))
    intro s;rw [Measure.deterministic_comp_eq_map];exact (difference_model hG s).map_eq

omit [DecidableEq σ] in
theorem radius_raw {G : Full ι} (hG : G.PosSemidef) (A J : Set (State σ ι)) (δ : ℝ≥0∞) :
    Experiment.radius (original G) Prod.fst A J δ=Experiment.radius (model (diffCov G)) Prod.fst A J δ := by
  unfold Experiment.radius;apply congrArg sInf;ext r;exact raw_feasible hG A J r δ

omit [DecidableEq σ] in
theorem scaled_feasible {G : Full ι} (hG : G.PosSemidef) {c : ℝ} (hc : 0<c)
    (F : Finset (Finset ι)) (J : Finset ι) {r δ : ℝ≥0∞}
    (h : Experiment.feasible (model (σ := σ) G) Prod.fst (coverage F) (nominal J) r δ) :
    Experiment.feasible (model (σ := σ) (c^2 • G)) Prod.fst (coverage F) (nominal J) (ENNReal.ofReal c*r) δ := by
  obtain ⟨K,hK,hh,hw⟩:=h
  let _:=hK
  refine ⟨scaledKernel c K,inferInstance,?_,scale_valid hG hc K _ _ _ (scale_nominal _ J) hw⟩
  have hcov:=scale_valid hG hc K _ _ _ (by rintro s ⟨A,hA,hS⟩;exact ⟨A,hA,scale_nominal _ A s hS⟩) hh
  simpa only [ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc)] using hcov

omit [DecidableEq σ] in
theorem scaled_radius_le {G : Full ι} (hG : G.PosSemidef) {c : ℝ} (hc : 0<c)
    (F : Finset (Finset ι)) (J : Finset ι) (δ : ℝ≥0∞) :
    Experiment.radius (model (σ := σ) (c^2 • G)) Prod.fst (coverage F) (nominal J) δ≤
      ENNReal.ofReal c*Experiment.radius (model (σ := σ) G) Prod.fst (coverage F) (nominal J) δ := by
  unfold Experiment.radius
  conv_rhs=>rw [sInf_eq_iInf']
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top]
  refine le_iInf ?_
  rintro ⟨r,hr⟩
  exact sInf_le (scaled_feasible hG hc F J hr)

omit [DecidableEq σ] in
theorem scaled_radius {G : Full ι} (hG : G.PosSemidef) {c : ℝ} (hc : 0<c)
    (F : Finset (Finset ι)) (J : Finset ι) (δ : ℝ≥0∞) :
    Experiment.radius (model (σ := σ) (c^2 • G)) Prod.fst (coverage F) (nominal J) δ=
      ENNReal.ofReal c*Experiment.radius (model (σ := σ) G) Prod.fst (coverage F) (nominal J) δ := by
  apply le_antisymm (scaled_radius_le hG hc F J δ)
  have he:=scaled_radius_le (σ := σ) (hG.smul (sq_nonneg c)) (inv_pos.mpr hc) F J δ
  rw [smul_smul,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hc.ne'),one_smul,ENNReal.ofReal_inv_of_pos hc] at he
  exact (mul_le_mul_right he (ENNReal.ofReal c)).trans_eq
    (ENNReal.mul_inv_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top)

omit [DecidableEq σ] in
theorem original_radius_precision {G : Full ι} (hG : G.PosSemidef) {N : ℝ} (hN : 0<N)
    (F : Finset (Finset ι)) (J : Finset ι) (δ : ℝ≥0∞) :
    Experiment.radius (original (σ := σ) (N⁻¹ • G)) Prod.fst (coverage F) (nominal J) δ=
      ENNReal.ofReal (√(N⁻¹))*Experiment.radius (model (σ := σ) (diffCov G)) Prod.fst (coverage F) (nominal J) δ := by
  rw [radius_raw (hG.smul (inv_nonneg.mpr hN.le))]
  have he : diffCov (N⁻¹ • G)= (√(N⁻¹))^2 • diffCov G := by
    rw [sq_sqrt (inv_nonneg.mpr hN.le),diffCov,Matrix.mul_smul,Matrix.smul_mul];rfl
  rw [he]
  exact scaled_radius (by simpa only [diffCov,conjTranspose_eq_transpose_of_trivial] using
    hG.mul_mul_conjTranspose_same (delta ι)) (sqrt_pos.mpr (inv_pos.mpr hN)) F J δ

end
end ConfidenceBalls.MultiFace
