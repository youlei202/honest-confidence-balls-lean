module

public import ConfidenceBalls.GaussianOrbitBounded

/-! Exact change of physical units for configuration widths. Scaling
also scales the nominal bias Gram and the reported radius. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
theorem scale_bias_gram (L c : ℝ) (M : Matrix σ ι ℝ) :
    scaledGram L (c•M)=c^2•scaledGram L M := by
  unfold scaledGram
  have he : scatter (c•M)=c^2•scatter M := by
    calc
      _ = (c•M)ᵀ*(c•M) := scatter_matrix (fun r j=>c*M r j)
      _ = c^2•(Mᵀ*M) := by rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
      _ = _ := congrArg (fun T : Matrix ι ι ℝ=>c^2•T) (scatter_matrix (fun r j=>M r j)).symm
  rw [he,smul_comm]

omit [DecidableEq σ] in
theorem scale_orbit_valid {G : Full ι} (hG : G.PosSemidef) {c : ℝ} (hc : 0<c)
    (K : Experiment.Rule (Data σ ι) (E σ)) (L : ℝ) (B : Matrix ι ι ℝ) (r δ : ℝ≥0∞)
    (h : Experiment.valid (model G) Prod.fst K (Prod.snd ⁻¹' physicalOrbit σ L B) r δ) :
    Experiment.valid (model (c^2•G)) Prod.fst (scaledKernel c K) (Prod.snd ⁻¹' physicalOrbit σ L (c^2•B))
      (ENNReal.ofReal c*r) δ := by
  intro s hs
  change scaledGram L s.2=c^2•B at hs
  have hmem : scaledState c⁻¹ s∈Prod.snd ⁻¹' physicalOrbit σ L B := by
    change scaledGram L (c⁻¹•s.2)=B
    calc
      _=(c⁻¹)^2•scaledGram L s.2:=scale_bias_gram L c⁻¹ (Matrix.of s.2)
      _=B:=by rw [hs,smul_smul,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hc.ne'),one_smul]
  have hbase:=h (scaledState c⁻¹ s) hmem
  rw [← scale_risk hG hc] at hbase
  have he : scaledState c (scaledState c⁻¹ s)=s := by simp [scaledState,smul_smul,hc.ne']
  have ht : c • (scaledState c⁻¹ s).1=s.1 := by simp [scaledState,smul_smul,hc.ne']
  simpa only [he,ht] using hbase

theorem scale_orbit_le (d : ℕ) {G : Full ι} (hG : G.PosSemidef) {c : ℝ} (hc : 0<c) (L : ℝ) (B : Matrix ι ι ℝ) :
    configurationRadius d L (c^2•G) (c^2•B)≤ENNReal.ofReal c*configurationRadius d L G B := by
  unfold configurationRadius Experiment.radius
  conv_rhs=>rw [sInf_eq_iInf']
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top]
  refine le_iInf ?_
  rintro ⟨r,k,hk,hcov,hw⟩
  let _:=hk
  have hh:=scale_valid hG hc k Set.univ ⊤ _ (fun _ _=>Set.mem_univ _) hcov
  rw [ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc)] at hh
  exact sInf_le ⟨scaledKernel c k,inferInstance,hh,scale_orbit_valid hG hc k L B _ _ hw⟩

theorem scale_orbit_radius (d : ℕ) {G : Full ι} (hG : G.PosSemidef) {c : ℝ} (hc : 0<c) (L : ℝ) (B : Matrix ι ι ℝ) :
    configurationRadius d L (c^2•G) (c^2•B)=ENNReal.ofReal c*configurationRadius d L G B := by
  apply le_antisymm (scale_orbit_le d hG hc L B)
  have he:=scale_orbit_le d (hG.smul (sq_nonneg c)) (inv_pos.mpr hc) L (c^2•B)
  simp only [smul_smul,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hc.ne'),one_smul,ENNReal.ofReal_inv_of_pos hc] at he
  exact (mul_le_mul_right he (ENNReal.ofReal c)).trans_eq
    (ENNReal.mul_inv_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top)

theorem normalized_orbit_precision (d : ℕ) {G : Full ι} (hG : G.PosSemidef) {N : ℝ} (hN : 0<N)
    (L : ℝ) (B : Matrix ι ι ℝ) :
    N*(configurationRadius d L (N⁻¹•G) (N⁻¹•B)).toReal^2/L=(configurationRadius d L G B).toReal^2/L := by
  have hh:=scale_orbit_radius d hG (sqrt_pos.mpr (inv_pos.mpr hN)) L B
  rw [sq_sqrt (inv_nonneg.mpr hN.le)] at hh
  rw [hh,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sqrt_nonneg _),mul_pow,sq_sqrt (inv_nonneg.mpr hN.le),
    mul_inv_cancel_left₀ hN.ne']

end
end ConfidenceBalls.MultiFace
