module

public import ConfidenceBalls.ContactJumpCovariance
public import ConfidenceBalls.RawRegistryCoordinates
public import ConfidenceBalls.GaussianRegistryTheorem

/-! A relative pilot error in the original stacked observation controls the
two-registry identification threshold at exactly the same relative scale. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

private theorem single_probe {d : ℕ} (p : StudyDesign d) (k : Fin d) (x : Option (Fin 2)→ℝ) :
    let Y : Data (Fin d) (Fin 2):=Pi.single k x
    ‖p.factor.toContinuousLinearMap.adjoint (encode Y)‖^2=Gram.loss (block p) x := by
  dsimp only
  rw [←encoded_quadratic,decode_encode]
  classical
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj;simp [Pi.single_eq_of_ne hj,Gram.loss]
  · simp

theorem relative_block {d : ℕ} (k : Fin d) {p q : StudyDesign d} (hp : (block p).IsHermitian)
    (hq : (block q).IsHermitian) {ε : ℝ} (h : RelativeShape p.factor q.factor ε) :
    (block q-(1-ε) • block p).PosSemidef ∧ ((1+ε) • block p-block q).PosSemidef := by
  have hh (x : Option (Fin 2)→ℝ) := h (encode (Pi.single k x))
  constructor
  · apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨hq.sub (hp.smul (by rfl)),?_⟩
    intro x
    have H:=(hh x).1
    rw [single_probe p k x,single_probe q k x] at H
    simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,sub_nonneg,Gram.loss] using H
  · apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨(hp.smul (by rfl)).sub hq,?_⟩
    intro x
    have H:=(hh x).2
    rw [single_probe p k x,single_probe q k x] at H
    simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,sub_nonneg,Gram.loss] using H

private theorem diag_difference (A B : Full (Fin 2)) (s : ℝ) :
    MultiFace.diag (diffCov (A-s • B))=MultiFace.diag (diffCov A)-s • MultiFace.diag (diffCov B) := by
  ext i j
  simp [MultiFace.diag,diffCov,Matrix.mul_sub,Matrix.sub_mul]

theorem threshold_sandwich {A B : Full (Fin 2)} (hA : A.PosDef) (hB : B.PosDef) {ε v : ℝ}
    (hlo : (B-(1-ε) • A).PosSemidef) (hhi : ((1+ε) • A-B).PosSemidef) (he : 0≤ε) (he' : ε<1)
    (hv : 0<v) (i j : Fin 2) (hij : i≠j) :
    (1-ε)*threshold A v i j≤threshold B v i j ∧ threshold B v i j≤(1+ε)*threshold A v i j := by
  have pd {X : Full (Fin 2)} (hx : X.PosDef) : (MultiFace.diag (diffCov X)).PosDef:=
    (congruence_posDef hx (delta_injective (ι:=Fin 2))).submatrix (Option.some_injective (Fin 2))
  have hh {X : Full (Fin 2)} (hx : X.PosSemidef) : (MultiFace.diag (diffCov X)).PosSemidef:=
    (cov_image (delta _) hx).submatrix some
  have h₀:=hh hlo
  rw [diag_difference] at h₀
  have h₁:=hh hhi
  have heq : MultiFace.diag (diffCov ((1+ε) • A-B))=(1+ε) • MultiFace.diag (diffCov A)-MultiFace.diag (diffCov B) := by
    ext x y;simp [MultiFace.diag,diffCov,Matrix.mul_sub,Matrix.sub_mul]
  rw [heq] at h₁
  exact contact_covariance_sandwich (pd hA) (pd hB) h₀ h₁ he he' hv i j hij

theorem relative_threshold {d : ℕ} (k : Fin d) {p q : StudyDesign d} (hp : (block p).PosDef) (hq : (block q).PosDef)
    {ε v : ℝ} (h : RelativeShape p.factor q.factor ε) (he : 0≤ε) (he' : ε<1) (hv : 0<v)
    (i j : Fin 2) (hij : i≠j) :
    |threshold (block q) v i j-threshold (block p) v i j|≤ε*threshold (block p) v i j := by
  obtain ⟨ha,hb⟩:=relative_block k hp.isHermitian hq.isHermitian h
  obtain ⟨h₀,h₁⟩:=threshold_sandwich hp hq ha hb he he' hv i j hij
  rw [abs_le]
  constructor <;> linarith

end
end ConfidenceBalls.Raw.Registry
