module

public import ConfidenceBalls.MultiGaussianCalibration

/-! Any full-row-rank collection of contrasts contracts the central
Wishart rate and the noncentral orbit cost. This includes the raw study
differences with a shared anchor. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory TraceGaussian
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι κ ρ η : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype η]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] [DecidableEq η]

omit [DecidableEq ρ] in
theorem contrast_rows {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (A : Matrix κ ι ℝ) :
    MeasurePreserving (color (ρ := ρ) A) (rows ρ G) (rows ρ (A*G*Aᵀ)) := by
  apply measurePreserving_pi
  intro r
  have he := linear_image A hG (0 : E ι)
  rw [map_zero] at he
  refine ⟨by fun_prop,?_⟩
  rw [row,row,Measure.map_map (by fun_prop) (by fun_prop),← he.map_eq,Measure.map_map (by fun_prop) he.measurable]
  rfl

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] in
theorem empirical_contrast (A : Matrix κ ι ℝ) (X : ρ→ι→ℝ) :
    empirical (color A X)=A*empirical X*Aᵀ := by
  unfold empirical
  rw [scatter_matrix,scatter_matrix,color_matrix,transpose_mul,transpose_transpose,
    Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem contrast_box (A : Matrix κ ι ℝ) (T : Matrix ι ι ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ {H : Matrix ι ι ℝ}, H∈box T δ → A*H*Aᵀ∈box (A*T*Aᵀ) ε := by
  let F (H : ι→ι→ℝ) : κ→κ→ℝ := A*Matrix.of H*Aᵀ
  have hc : Continuous F := by
    unfold F
    apply continuous_pi;intro i;apply continuous_pi;intro j
    simp only [Matrix.mul_apply,Matrix.of_apply]
    fun_prop
  obtain ⟨s,hs,hh⟩:=(Metric.continuousAt_iff (f := F) (a := fun i j=>T i j)).mp hc.continuousAt ε hε
  refine ⟨s/2,by positivity,?_⟩
  intro H hH
  have hd : dist (fun i j=>H i j) (fun i j=>T i j)≤s/2 :=
    (dist_pi_le_iff (by positivity)).mpr fun i=>(dist_pi_le_iff (by positivity)).mpr fun j=>by
      rw [Real.dist_eq];exact hH i j
  have hC:=hh (lt_of_le_of_lt hd (by linarith))
  intro i j
  change |F H i j-F T i j|≤ε
  rw [← Real.dist_eq]
  exact ((dist_le_pi_dist (F H i) (F T i) j).trans (dist_le_pi_dist (F H) (F T) i)).trans hC.le

omit [DecidableEq ι] [DecidableEq κ] in
theorem congruence_posDef {T : Matrix ι ι ℝ} (hT : T.PosDef) {A : Matrix κ ι ℝ}
    (hA : Function.Injective A.vecMul) : (A*T*Aᵀ).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hT.mul_mul_conjTranspose_same hA

/-- Data processing under a general contrast map, proved by comparing
small-ball probabilities in the original and transformed experiments. -/
theorem divergence_contrast {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef)
    (A : Matrix κ ι ℝ) (hA : Function.Injective A.vecMul) :
    divergence (A*G*Aᵀ) (A*T*Aᵀ) ≤ divergence G T := by
  by_contra! h
  let D := divergence G T
  let D' := divergence (A*G*Aᵀ) (A*T*Aᵀ)
  let e := (D'-D)/3
  have he : 0<e := by dsimp [e,D,D'];linarith
  obtain ⟨a,ha,hl⟩:=local_exponent hG hT he
  obtain ⟨b,hb,hu⟩:=local_exponent (congruence_posDef hG hA) (congruence_posDef hT hA) he
  obtain ⟨δ,hδ,hi⟩:=contrast_box A T hb
  obtain ⟨n₁,h₁⟩:=hl (min a δ) (lt_min ha hδ) (min_le_left ..)
  obtain ⟨n₂,h₂⟩:=hu b hb le_rfl
  let n := max n₁ n₂+1
  have hn : 0<(n:ℝ) := by dsimp [n];positivity
  have hlo := (h₁ n (by dsimp [n];omega)).1
  have hhi := (h₂ n (by dsimp [n];omega)).2
  let s : Set (Fin n→ι→ℝ) := empirical ⁻¹' box T (min a δ)
  let t : Set (Fin n→κ→ℝ) := empirical ⁻¹' box (A*T*Aᵀ) b
  have mt : MeasurableSet t := measurable_empirical (measurable_box _ _)
  have mp := contrast_rows (ρ := Fin n) hG.posSemidef A
  have hsub : s⊆color A ⁻¹' t := by
    intro X hx
    change empirical (color A X)∈box (A*T*Aᵀ) b
    rw [empirical_contrast]
    exact hi <| fun i j=>(hx i j).trans (min_le_right ..)
  have hpr : (rows (Fin n) G).real s≤(rows (Fin n) (A*G*Aᵀ)).real t := by
    apply (measureReal_mono hsub (measure_ne_top (rows (Fin n) G) _)).trans
    exact (congrArg ENNReal.toReal (mp.measure_preimage mt.nullMeasurableSet)).le
  have hh := exp_le_exp.mp (hlo.trans (hpr.trans hhi))
  change -(n:ℝ)*(D+e)≤ -(n:ℝ)*(D'-e) at hh
  have he' : D+e<D'-e := by dsimp [e,D,D'];linarith
  linarith [mul_lt_mul_of_pos_left he' hn]

theorem cost_contrast {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef)
    (A : Matrix κ ι ℝ) (hA : Function.Injective A.vecMul) {a : ℝ} (ha : 0<a) :
    wishartCost a (A*G*Aᵀ) (A*T*Aᵀ)≤wishartCost a G T := by
  let V := a⁻¹ • T
  have hV : V.PosDef := hT.smul (inv_pos.mpr ha)
  have he : a • V=T := by simp [V,smul_smul,ha.ne']
  have hm : a • (A*V*Aᵀ)=A*T*Aᵀ := calc
    _ = A*(a • V)*Aᵀ := by simp only [Matrix.mul_smul,Matrix.smul_mul]
    _ = _ := congrArg (fun Z=>A*Z*Aᵀ) he
  rw [← hm,cost_scale (congruence_posDef hV hA) ha,← he,cost_scale hV ha]
  exact mul_le_mul_of_nonneg_left (divergence_contrast hG hV A hA) ha.le

theorem mahalanobis_contrast {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (A : Matrix κ ι ℝ) (hA : Function.Injective A.vecMul) (x : ι→ℝ) :
    Gram.loss (A*G*Aᵀ)⁻¹ (A*ᵥx)≤Gram.loss G⁻¹ x := by
  obtain ⟨F,hF,hcov⟩:=factor_of_posDef hG
  let z := F⁻¹ *ᵥ x
  have hz : F*ᵥz=x := by dsimp [z];rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF),one_mulVec]
  have hx : Gram.loss G⁻¹ x=GaussianNorm.normSq z := by
    rw [← hcov,Gram.loss,Matrix.mul_inv_rev,← transpose_nonsing_inv,← mulVec_mulVec,dotProduct_transpose_mulVec]
    simp [GaussianNorm.normSq,dotProduct,z,pow_two]
  have hc : (A*F)*(A*F)ᵀ=A*G*Aᵀ := by rw [← hcov,transpose_mul];simp only [Matrix.mul_assoc]
  have hh:=projected_energy (A*F) (congruence_posDef hG hA) hc z
  rwa [← mulVec_mulVec,hz,← hx] at hh

omit [DecidableEq η] in
theorem orbit_contrast {G S B : Matrix ι ι ℝ} (hG : G.PosDef) (A : Matrix κ ι ℝ)
    (hA : Function.Injective A.vecMul) {a c : ℝ} (ha : 0<a) (h : orbitAccept η G a c S B) :
    orbitAccept η (A*G*Aᵀ) a c (A*S*Aᵀ) (A*B*Aᵀ) := by
  obtain ⟨T,Y,M,hT,hS,hB,hc⟩:=h
  refine ⟨A*T*Aᵀ,Y*Aᵀ,M*Aᵀ,congruence_posDef hT hA,?_,?_,?_⟩
  · rw [← hS,Matrix.mul_add,Matrix.add_mul,transpose_mul,transpose_transpose];simp only [Matrix.mul_assoc]
  · rw [← hB,transpose_mul,transpose_transpose];simp only [Matrix.mul_assoc]
  · have he (r : η) : (Y*Aᵀ-M*Aᵀ) r = A *ᵥ ((Y-M) r) := by
      rw [← Matrix.sub_mul]
      ext j;change (∑i,(Y-M) r i*A j i)=∑i,A j i*(Y-M) r i
      exact Finset.sum_congr rfl fun _ _=>mul_comm ..
    simp_rw [he]
    exact (add_le_add (cost_contrast hG hT A hA ha)
      (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun r _=>mahalanobis_contrast hG A hA ((Y-M) r))) (by norm_num))).trans hc

end
end ConfidenceBalls.MultiGaussian
