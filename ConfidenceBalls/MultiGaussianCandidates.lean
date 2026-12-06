module

public import ConfidenceBalls.MultiGaussianExperiment

/-! Explicit feasible factors for the joint reliable-column cost and
the diagnostic cost at the true bias Gram. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory TraceGaussian
open scoped ENNReal Matrix

noncomputable section

variable {ι κ ρ σ η : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype σ] [Fintype η]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] [DecidableEq σ] [DecidableEq η]

def factorRows (L : ℝ) (X : ρ→ι→ℝ) : Matrix ρ ι ℝ := (√L)⁻¹ • Matrix.of X

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
theorem factor_scatter (X : ρ→ι→ℝ) {L : ℝ} (hL : 0<L) :
    (factorRows L X)ᵀ*factorRows L X=scaledGram L X := by
  rw [factorRows,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,inv_pow,
    sq_sqrt hL.le,scaledGram,scatter_matrix]

def jointAccept (f : κ→ι) (G : Matrix ι ι ℝ) (a c : ℝ) (S : Matrix ι ι ℝ) : Prop :=
  ∃ T : Matrix ι ι ℝ, T.PosDef ∧ (S-T).PosSemidef ∧
    wishartCost a G T+((G.submatrix f f)⁻¹*(S-T).submatrix f f).trace/2≤c

def orbitAccept (η : Type*) [Fintype η] (G : Matrix ι ι ℝ) (a c : ℝ)
    (S B : Matrix ι ι ℝ) : Prop :=
  ∃ (T : Matrix ι ι ℝ) (Y M : Matrix η ι ℝ), T.PosDef ∧ Yᵀ*Y+T=S ∧ Mᵀ*M=B ∧
    wishartCost a G T+(∑r, Gram.loss G⁻¹ ((Y-M) r))/2≤c

omit [DecidableEq ι] in
theorem projected_energy (A : Matrix κ ι ℝ) {H : Matrix κ κ ℝ} (hp : H.PosDef)
    (he : A*Aᵀ=H) (z : ι→ℝ) : Gram.loss H⁻¹ (A*ᵥz) ≤ GaussianNorm.normSq z := by
  let x := A*ᵥ z
  let y := H⁻¹ *ᵥ x
  let u := Aᵀ *ᵥ y
  have hdot : z ⬝ᵥ u=y ⬝ᵥ x := dotProduct_transpose_mulVec A z y
  have hu : u ⬝ᵥ u=y ⬝ᵥ x := by
    change (Aᵀ *ᵥ y) ⬝ᵥ Aᵀ *ᵥ y=_
    rw [dotProduct_transpose_mulVec,mulVec_mulVec,he,Gram.solve hp]
  have hn : 0≤(z-u) ⬝ᵥ (z-u) := Finset.sum_nonneg fun i _=>mul_self_nonneg _
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm u z,hdot,hu] at hn
  change x ⬝ᵥ y ≤ _
  rw [dotProduct_comm]
  change y ⬝ᵥ x ≤ ∑i, (z i)^2
  simpa only [dotProduct,← sq] using (show y ⬝ᵥ x≤z ⬝ᵥ z by linarith)

omit [DecidableEq ι] in
theorem face_energy {G : Matrix ι ι ℝ} (hG : G.PosDef) {A : Matrix ι ι ℝ} (hA : A*Aᵀ=G)
    (f : κ→ι) (hf : Function.Injective f) (z : ι→ℝ) :
    Gram.loss (G.submatrix f f)⁻¹ (fun j=>(A *ᵥ z) (f j)) ≤ GaussianNorm.normSq z := by
  let B := A.submatrix f id
  have he : B*Bᵀ=G.submatrix f f := by rw [← hA];rfl
  exact projected_energy B (hG.submatrix hf) he z

omit [DecidableEq ι] in
private theorem scaled_loss (G : Matrix ι ι ℝ) (c : ℝ) (z : ι→ℝ) :
    Gram.loss G (c • z)=c^2*Gram.loss G z := by
  rw [Gram.loss,Gram.loss,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul];ring

omit [DecidableEq ι] [DecidableEq η] in
/-- Only the coordinates declared reliable must have zero means for the
joint cost. Their Mahalanobis energy is bounded by the energy of the
full whitened noise even when those coordinates are correlated. -/
theorem face_penalty {G : Matrix ι ι ℝ} (hG : G.PosDef) {A : Matrix ι ι ℝ} (hA : A*Aᵀ=G)
    (f : κ→ι) (hf : Function.Injective f) (top : η→ι→ℝ) (z : η×ι→ℝ)
    (hm : ∀r j,top r (f j)=0) {L : ℝ} (hL : 0<L) :
    ((G.submatrix f f)⁻¹*(scaledGram L (top+color A (unflatten z))).submatrix f f).trace/2≤noiseEnergy z/L := by
  let Y := top+color A (unflatten z)
  let V (r : η) (j : κ) := Y r (f j)
  have he : (scaledGram L Y).submatrix f f=scaledGram L V := by
    ext i j;change L⁻¹*scatter Y (f i) (f j)=L⁻¹*scatter V i j;simp [scatter_entry,V]
  have hh (r : η) : V r=fun j=>(A *ᵥ unflatten z r) (f j) := by
    ext j;simp [V,Y,hm,color]
  have hs : ∑r, Gram.loss (G.submatrix f f)⁻¹ (V r) ≤ ∑r,GaussianNorm.normSq (unflatten z r) :=
    Finset.sum_le_sum (fun r _=>by rw [hh]; exact face_energy hG hA f hf _)
  have hn : ∑r,GaussianNorm.normSq (unflatten z r)=GaussianNorm.normSq z := by simp [GaussianNorm.normSq,unflatten,Fintype.sum_prod_type]
  rw [hn] at hs
  change ((G.submatrix f f)⁻¹*(scaledGram L Y).submatrix f f).trace/2≤_
  rw [he,scaledGram,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,trace_scatter,noiseEnergy]
  field_simp
  linarith

omit [DecidableEq η] in
/-- The factor penalty uses the actual difference between observed and
mean factors. No row or bias-size bound enters the comparison. -/
theorem orbit_penalty {G : Matrix ι ι ℝ} (hG : G.PosDef) {A : Matrix ι ι ℝ} (hA : A*Aᵀ=G)
    (top : η→ι→ℝ) (z : η×ι→ℝ) {L : ℝ} (hL : 0<L) :
    (∑r,Gram.loss G⁻¹ ((factorRows L (top+color A (unflatten z))-factorRows L top) r))/2≤noiseEnergy z/L := by
  have hh (r : η) : (factorRows L (top+color A (unflatten z))-factorRows L top) r =
      (√L)⁻¹ • (A *ᵥ unflatten z r) := by
    ext j;change (√L)⁻¹*(top r j+(A *ᵥ unflatten z r) j)-(√L)⁻¹*top r j=(√L)⁻¹*(A *ᵥ unflatten z r) j;ring
  simp_rw [hh,scaled_loss,inv_pow,sq_sqrt hL.le]
  rw [← Finset.mul_sum,noiseEnergy]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (r:η) _=>projected_energy A hG hA (unflatten z r))
  have hn : ∑r:η,GaussianNorm.normSq (unflatten z r)=GaussianNorm.normSq z := by simp [GaussianNorm.normSq,unflatten,Fintype.sum_prod_type]
  rw [hn] at hs
  field_simp
  linarith

end
end ConfidenceBalls.MultiGaussian
