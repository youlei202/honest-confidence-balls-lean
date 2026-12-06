module

public import ConfidenceBalls.GaussianLabelEndpoints
public import ConfidenceBalls.GaussianRevealedGLS
public import ConfidenceBalls.GaussianOrbitPrecision

/-! Exact finite-sample transport of the unknown-label experiment between
raw Gaussian measurements with covariance Γ/N and unit-precision anchor
and difference observations. The physical shell scales with the noise. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

omit [DecidableEq σ] in
theorem scale_label_valid {G : Full ι} (hG : G.PosSemidef) {c : ℝ} (hc : 0<c)
    (K : Experiment.Rule (Data σ ι) (E σ)) (A : Finset ι) (L : ℝ) (B : Matrix ι ι ℝ) (r δ : ℝ≥0∞)
    (h : Experiment.valid (model G) Prod.fst K (nominal A∩Prod.snd ⁻¹' physicalOrbit σ L B) r δ) :
    Experiment.valid (model (c^2•G)) Prod.fst (scaledKernel c K) (nominal A∩Prod.snd ⁻¹' physicalOrbit σ L (c^2•B))
      (ENNReal.ofReal c*r) δ := by
  intro s hs
  obtain ⟨hA,hB⟩:=hs
  change scaledGram L s.2=c^2•B at hB
  have hmem : scaledState c⁻¹ s∈Prod.snd ⁻¹' physicalOrbit σ L B := by
    change scaledGram L (c⁻¹•s.2)=B
    calc
      _=(c⁻¹)^2•scaledGram L s.2:=scale_bias_gram L c⁻¹ (Matrix.of s.2)
      _=B:=by rw [hB,smul_smul,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hc.ne'),one_smul]
  have hbase:=h (scaledState c⁻¹ s) ⟨scale_nominal _ A s hA,hmem⟩
  rw [← scale_risk hG hc] at hbase
  have he : scaledState c (scaledState c⁻¹ s)=s := by simp [scaledState,smul_smul,hc.ne']
  have ht : c • (scaledState c⁻¹ s).1=s.1 := by simp [scaledState,smul_smul,hc.ne']
  simpa only [he,ht] using hbase

theorem scale_label_le (d : ℕ) {G : Full ι} (hG : G.PosSemidef) {c : ℝ} (hc : 0<c)
    (F : Finset (Finset ι)) (A : Finset ι) (L : ℝ) (B : Matrix ι ι ℝ) :
    labelRadius d L (c^2•G) F A (c^2•B)≤ENNReal.ofReal c*labelRadius d L G F A B := by
  unfold labelRadius Experiment.radius
  conv_rhs=>rw [sInf_eq_iInf']
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top]
  refine le_iInf ?_
  rintro ⟨r,k,hk,hcov,hw⟩
  let _:=hk
  have hh:=scale_valid hG hc k (coverage F) ⊤ _ (by rintro s ⟨J,hJ,hS⟩;exact ⟨J,hJ,scale_nominal _ J s hS⟩) hcov
  rw [ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc)] at hh
  exact sInf_le ⟨scaledKernel c k,inferInstance,hh,scale_label_valid hG hc k A L B _ _ hw⟩

theorem scale_label_radius (d : ℕ) {G : Full ι} (hG : G.PosSemidef) {c : ℝ} (hc : 0<c)
    (F : Finset (Finset ι)) (A : Finset ι) (L : ℝ) (B : Matrix ι ι ℝ) :
    labelRadius d L (c^2•G) F A (c^2•B)=ENNReal.ofReal c*labelRadius d L G F A B := by
  apply le_antisymm (scale_label_le d hG hc F A L B)
  have he:=scale_label_le d (hG.smul (sq_nonneg c)) (inv_pos.mpr hc) F A L (c^2•B)
  simp only [smul_smul,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hc.ne'),one_smul,ENNReal.ofReal_inv_of_pos hc] at he
  exact (mul_le_mul_right he (ENNReal.ofReal c)).trans_eq
    (ENNReal.mul_inv_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top)

end
end ConfidenceBalls.MultiFace

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

def rawShell (d : ℕ) (N L : ℝ) (i : Fin 2) (b : ℝ) : Set (State (Fin d) (Fin 2)) :=
  nominal (freeFace i)∩Prod.snd ⁻¹' physicalOrbit (Fin d) L (N⁻¹•spike b (registry i))

theorem raw_shell_iff (d : ℕ) {N L : ℝ} (hN : 0<N) (hL : 0<L) (i : Fin 2) (b : ℝ) (s : State (Fin d) (Fin 2)) :
    s∈rawShell d N L i b ↔ s∈nominal (freeFace i) ∧ N*GaussianNorm.normSq (fun r=>s.2 r i)/L=b := by
  have coeff : N*GaussianNorm.normSq (fun r=>s.2 r i)/L=b ↔ L⁻¹*GaussianNorm.normSq (fun r=>s.2 r i)=N⁻¹*b := by
    field_simp [hN.ne',hL.ne']
  have gram (h : s∈nominal (freeFace i)) : scaledGram L s.2=spike (L⁻¹*GaussianNorm.normSq (fun r=>s.2 r i)) (registry i) := by
    rw [scaledGram,scatter_matrix,supported_gram i (Matrix.of s.2) h]
    simp only [GaussianNorm.normSq,spike,smul_smul,Matrix.of_apply]
  have target : N⁻¹•spike b (registry i)=spike (N⁻¹*b) (registry i):=by simp only [spike,smul_smul]
  constructor
  · intro ⟨hc,hs⟩
    change scaledGram L s.2=N⁻¹•spike b (registry i) at hs
    rw [gram hc,target] at hs
    have hh:=congrArg (fun Z : RegistryGram=>Z i i) hs
    exact ⟨hc,coeff.mpr (by simpa [spike,vecMulVec_apply,registry] using hh)⟩
  · rintro ⟨hc,hw⟩
    refine ⟨hc,?_⟩
    change scaledGram L s.2=N⁻¹•spike b (registry i)
    rw [gram hc,target,coeff.mp hw]

def rawSquared (d : ℕ) (N L : ℝ) (Γ : Full (Fin 2)) (i j : Fin 2) (b : ℝ) :=
  N*(Experiment.radius (original (N⁻¹•Γ)) Prod.fst (coverage (twoFaces i j)) (rawShell d N L i b) (SingleLower.ee (-L))).toReal^2/L

theorem diff_precision (Γ : Full (Fin 2)) {N : ℝ} (hN : 0<N) :
    diffCov (N⁻¹•Γ)=(√(N⁻¹))^2•diffCov Γ := by
  rw [sq_sqrt (inv_nonneg.mpr hN.le),diffCov,Matrix.mul_smul,Matrix.smul_mul];rfl

theorem raw_squared (d : ℕ) {N : ℝ} (hN : 0<N) (L : ℝ) {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (b : ℝ) :
    rawSquared d N L Γ i j b=labelSquared d L (diffCov Γ) (twoFaces i j) i b := by
  have hG : (diffCov Γ).PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  have hh:=scale_label_radius d hG.posSemidef (sqrt_pos.mpr (inv_pos.mpr hN)) (twoFaces i j) (freeFace i) L (spike b (registry i))
  rw [sq_sqrt (inv_nonneg.mpr hN.le)] at hh
  rw [rawSquared,radius_raw (hΓ.posSemidef.smul (inv_nonneg.mpr hN.le)),diff_precision Γ hN,sq_sqrt (inv_nonneg.mpr hN.le)]
  change N*(labelRadius d L (N⁻¹•diffCov Γ) (twoFaces i j) (freeFace i) (N⁻¹•spike b (registry i))).toReal^2/L=_
  rw [hh,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sqrt_nonneg _),mul_pow,sq_sqrt (inv_nonneg.mpr hN.le),mul_inv_cancel_left₀ hN.ne']
  rfl

end
end ConfidenceBalls.Contact
