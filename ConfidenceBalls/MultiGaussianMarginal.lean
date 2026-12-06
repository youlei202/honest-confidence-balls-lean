module

public import ConfidenceBalls.MultiGaussianNoncentral

/-! Marginalization contracts the central Wishart rate and Mahalanobis
energy, so the complete joint and marginal diagnostic constraints use
the same realization of the finite-sample confidence pivot. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory TraceGaussian
open scoped ENNReal Matrix

noncomputable section

variable {ι κ ρ η : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype η]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] [DecidableEq η]

def columns (f : κ→ι) (X : ρ→ι→ℝ) (r : ρ) (j : κ) := X r (f j)

private def selector (f : κ→ι) : Matrix κ ι ℝ := fun i j=>if f i=j then 1 else 0

omit [Fintype κ] [DecidableEq κ] in
private theorem selector_action (f : κ→ι) (x : ι→ℝ) (j : κ) : (selector f *ᵥ x) j=x (f j) := by
  simp [selector,mulVec,dotProduct]

omit [Fintype κ] [DecidableEq κ] in
private theorem selector_cov (f : κ→ι) (G : Matrix ι ι ℝ) : selector f*G*(selector f)ᵀ=G.submatrix f f := by
  ext i j;simp [selector,Matrix.mul_apply]

theorem marginal_row {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (f : κ→ι) :
    MeasurePreserving (fun x j=>x (f j)) (row G) (row (G.submatrix f f)) := by
  have he := linear_image (selector f) hG (0 : E ι)
  rw [map_zero,selector_cov] at he
  refine ⟨by fun_prop,?_⟩
  rw [row,row,Measure.map_map (by fun_prop) (by fun_prop),← he.map_eq,Measure.map_map (by fun_prop) he.measurable]
  congr 1;funext x j
  exact (selector_action f _ j).symm

omit [DecidableEq ρ] in
theorem marginal_rows {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (f : κ→ι) :
    MeasurePreserving (columns (ρ := ρ) f) (rows ρ G) (rows ρ (G.submatrix f f)) :=
  measurePreserving_pi _ _ (fun _=>marginal_row hG f)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] in
theorem empirical_columns (f : κ→ι) (X : ρ→ι→ℝ) :
    empirical (columns f X)=(empirical X).submatrix f f := by
  ext i j;change _*scatter (columns f X) i j=_*scatter X (f i) (f j)
  simp [scatter_entry,columns]

/-- Comparison of the two actual local Gaussian probabilities proves
data processing for the explicit trace-log-determinant cost. -/
theorem divergence_marginal {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef)
    (f : κ→ι) (hf : Function.Injective f) :
    divergence (G.submatrix f f) (T.submatrix f f) ≤ divergence G T := by
  by_contra! h
  let D := divergence G T
  let D' := divergence (G.submatrix f f) (T.submatrix f f)
  let e := (D'-D)/3
  have he : 0<e := by dsimp [e,D,D'];linarith
  obtain ⟨a,ha,hl⟩:=local_exponent hG hT he
  obtain ⟨b,hb,hu⟩:=local_exponent (hG.submatrix hf) (hT.submatrix hf) he
  let δ := min a b
  have hδ : 0<δ := lt_min ha hb
  obtain ⟨n₁,h₁⟩:=hl δ hδ (min_le_left ..)
  obtain ⟨n₂,h₂⟩:=hu δ hδ (min_le_right ..)
  let n := max n₁ n₂+1
  have hn : 0<(n:ℝ) := by dsimp [n];positivity
  have hlo := (h₁ n (by dsimp [n];omega)).1
  have hhi := (h₂ n (by dsimp [n];omega)).2
  let s : Set (Fin n→ι→ℝ) := empirical ⁻¹' box T δ
  let t : Set (Fin n→κ→ℝ) := empirical ⁻¹' box (T.submatrix f f) δ
  have mt : MeasurableSet t := measurable_empirical (measurable_box _ _)
  have mp := marginal_rows (ρ := Fin n) hG.posSemidef f
  have hsub : s⊆columns f ⁻¹' t := by
    intro X hx
    change empirical (columns f X)∈box (T.submatrix f f) δ
    rw [empirical_columns];exact fun i j=>hx (f i) (f j)
  have hpr : (rows (Fin n) G).real s≤(rows (Fin n) (G.submatrix f f)).real t := by
    apply (measureReal_mono hsub (measure_ne_top (rows (Fin n) G) _)).trans
    exact (congrArg ENNReal.toReal (mp.measure_preimage mt.nullMeasurableSet)).le
  have hh := exp_le_exp.mp (hlo.trans (hpr.trans hhi))
  change -(n:ℝ)*(D+e)≤ -(n:ℝ)*(D'-e) at hh
  have he' : D+e<D'-e := by dsimp [e,D,D']; linarith
  linarith [mul_lt_mul_of_pos_left he' hn]

theorem cost_marginal {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef)
    (f : κ→ι) (hf : Function.Injective f) {a : ℝ} (ha : 0<a) :
    wishartCost a (G.submatrix f f) (T.submatrix f f)≤wishartCost a G T := by
  let V := a⁻¹ • T
  have hV : V.PosDef := hT.smul (inv_pos.mpr ha)
  have he : a • V=T := by simp [V,smul_smul,ha.ne']
  have hm : a • (V.submatrix f f)=T.submatrix f f := congrArg (fun Z : Matrix ι ι ℝ=>Z.submatrix f f) he
  rw [← hm,cost_scale (hV.submatrix hf) ha,← he,cost_scale hV ha]
  exact mul_le_mul_of_nonneg_left (divergence_marginal hG hV f hf) ha.le

theorem mahalanobis_marginal {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (f : κ→ι) (hf : Function.Injective f) (x : ι→ℝ) :
    Gram.loss (G.submatrix f f)⁻¹ (fun j=>x (f j)) ≤ Gram.loss G⁻¹ x := by
  obtain ⟨A,hA,hcov⟩:=factor_of_posDef hG
  let z := A⁻¹ *ᵥ x
  have hz : A*ᵥz=x := by dsimp [z];rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),one_mulVec]
  have hx : Gram.loss G⁻¹ x=GaussianNorm.normSq z := by
    rw [← hcov,Gram.loss,Matrix.mul_inv_rev,← transpose_nonsing_inv,← mulVec_mulVec,dotProduct_transpose_mulVec]
    simp [GaussianNorm.normSq,dotProduct,z,pow_two]
  have hh:=face_energy hG hcov f hf z
  rwa [hz,← hx] at hh

omit [DecidableEq η] in
theorem orbit_marginal {G S B : Matrix ι ι ℝ} (hG : G.PosDef)
    (f : κ→ι) (hf : Function.Injective f) {a c : ℝ} (ha : 0<a) (h : orbitAccept η G a c S B) :
    orbitAccept η (G.submatrix f f) a c (S.submatrix f f) (B.submatrix f f) := by
  obtain ⟨T,Y,M,hT,hS,hB,hc⟩:=h
  refine ⟨T.submatrix f f,Y.submatrix id f,M.submatrix id f,hT.submatrix hf,?_,?_,?_⟩
  · rw [← hS,Matrix.submatrix_add];rfl
  · rw [← hB];rfl
  · exact (add_le_add (cost_marginal hG hT f hf ha)
      (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun r _=>mahalanobis_marginal hG f hf ((Y-M) r))) (by norm_num))).trans hc

end
end ConfidenceBalls.MultiGaussian
