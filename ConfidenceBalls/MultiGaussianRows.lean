module

public import ConfidenceBalls.MultiWishartPivot
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Row rotations preserve Gaussian matrix noise even with correlated
columns. The proof uses only independent scalar normals and linear images. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory TraceGaussian
open scoped ENNReal Matrix Kronecker

noncomputable section

variable {ι κ ρ σ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] [DecidableEq σ]

theorem white_image (B : Matrix κ ι ℝ) :
    MeasurePreserving (fun x : ι → ℝ => B *ᵥ x) (noiseLaw ι) (row (B*Bᵀ)) := by
  have h0 : MeasurePreserving (WithLp.toLp 2) (noiseLaw ι) (multivariateGaussian 0 (1:Matrix ι ι ℝ)) := by
    rw [multivariateGaussian_zero_one]; exact ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have h := (unit_linear_image B (0:E ι)).comp h0
  rw [map_zero] at h
  exact (show MeasurePreserving WithLp.ofLp (multivariateGaussian (0:E κ) (B*Bᵀ)) (row (B*Bᵀ)) from
    ⟨by fun_prop,rfl⟩).comp h

theorem row_white : row (1 : Matrix ι ι ℝ)=noiseLaw ι := by
  have hm := (white_image (1 : Matrix ι ι ℝ)).map_eq
  simpa only [transpose_one,mul_one,one_mulVec,Measure.map_id'] using hm.symm

def flatten (X : ρ→ι→ℝ) (i : ρ×ι) := X i.1 i.2

omit [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ] in
@[fun_prop] theorem measurable_flatten : Measurable (@flatten ρ ι) := by
  unfold flatten;fun_prop

def unflatten (z : ρ×ι→ℝ) (r : ρ) (j : ι) := z (r,j)

omit [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ] in
@[fun_prop] theorem measurable_unflatten : Measurable (@unflatten ρ ι) := by
  unfold unflatten;fun_prop

omit [DecidableEq ρ] in
theorem flatten_white : MeasurePreserving (flatten : (ρ→ι→ℝ)→_) (rows ρ (1:Matrix ι ι ℝ)) (noiseLaw (ρ×ι)) := by
  refine ⟨measurable_flatten,?_⟩
  change _=Measure.pi (fun _ : ρ×ι=>gaussianReal 0 1)
  symm;apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply measurable_flatten (MeasurableSet.univ_pi hs)]
  have he : flatten ⁻¹' (univ.pi s) = univ.pi (fun r : ρ=>univ.pi (fun i : ι=>s (r,i))) := by
    ext z;simp [flatten,Set.mem_pi,Prod.forall]
  rw [he,rows,Measure.pi_pi]
  simp_rw [row_white,noiseLaw,GaussianNorm.law,Measure.pi_pi]
  rw [Fintype.prod_prod_type];rfl

omit [DecidableEq ρ] in
theorem unflatten_white : MeasurePreserving (unflatten : (ρ×ι →ℝ)→_) (noiseLaw (ρ×ι)) (rows ρ (1:Matrix ι ι ℝ)) := by
  refine ⟨measurable_unflatten,?_⟩
  rw [← (flatten_white (ρ := ρ) (ι := ι)).map_eq,Measure.map_map measurable_unflatten measurable_flatten]
  exact Measure.map_id

def rotate (U : Matrix σ ρ ℝ) (X : ρ→ι→ℝ) (r : σ) (i : ι) := (U*Matrix.of X) r i

omit [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq ρ] [DecidableEq σ] in
@[fun_prop] theorem measurable_rotate (U : Matrix σ ρ ℝ) : Measurable (@rotate ι ρ σ _ U) := by
  unfold rotate;simp only [Matrix.mul_apply,Matrix.of_apply];fun_prop

theorem rotate_white (U : Matrix σ ρ ℝ) (hU : U*Uᵀ=1) :
    MeasurePreserving (rotate U) (rows ρ (1:Matrix ι ι ℝ)) (rows σ (1:Matrix ι ι ℝ)) := by
  let B := U ⊗ₖ (1:Matrix ι ι ℝ)
  have ht : Bᵀ=Uᵀ ⊗ₖ (1:Matrix ι ι ℝ) := by
    dsimp only [B]; rw [← kroneckerMap_transpose,transpose_one]
  have hb : B*Bᵀ=1 := by rw [ht,show B=U ⊗ₖ (1:Matrix ι ι ℝ) from rfl,← mul_kronecker_mul,hU,mul_one,one_kronecker_one]
  have hg := white_image B
  rw [hb,row_white] at hg
  have he : rotate U = (unflatten : (σ×ι→ℝ)→_) ∘ (fun x=>B *ᵥ x) ∘ flatten := by
    funext X r i
    change (∑t,U r t*X t i) = ∑p : ρ×ι, (U r p.1*(1:Matrix ι ι ℝ) i p.2)*X p.1 p.2
    rw [Fintype.sum_prod_type];simp [Matrix.one_apply]
  rw [he]
  exact unflatten_white.comp (hg.comp flatten_white)

def color (A : Matrix ι κ ℝ) (X : ρ→κ→ℝ) (r : ρ) := A *ᵥ X r

omit [DecidableEq ρ] in
theorem color_rows (A : Matrix ι κ ℝ) :
    MeasurePreserving (color A) (rows ρ (1:Matrix κ κ ℝ)) (rows ρ (A*Aᵀ)) := by
  have h : MeasurePreserving (fun x : κ→ℝ=>A *ᵥ x) (row (1:Matrix κ κ ℝ)) (row (A*Aᵀ)) := by
    rw [row_white];exact white_image A
  exact measurePreserving_pi _ _ (fun _=>h)

omit [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] in
theorem color_matrix (A : Matrix ι κ ℝ) (X : ρ→κ→ℝ) : Matrix.of (color A X)=Matrix.of X*Aᵀ := by
  ext r i
  change (∑j,A i j*X r j)=(∑j,X r j*A i j)
  exact Finset.sum_congr rfl fun _ _=>mul_comm ..

theorem rotate_rows {G : Matrix ι ι ℝ} (hG : G.PosDef) (U : Matrix σ ρ ℝ) (hU : U*Uᵀ=1) :
    MeasurePreserving (rotate U) (rows ρ G) (rows σ G) := by
  obtain ⟨A,_,rfl⟩:=factor_of_posDef hG
  refine ⟨measurable_rotate U,?_⟩
  have hc := color_rows (ρ := ρ) A
  have hm := (color_rows (ρ := σ) A).comp (rotate_white (ι := ι) U hU)
  rw [← hc.map_eq,Measure.map_map (measurable_rotate _) hc.measurable,← hm.map_eq]
  congr 1;funext X r i
  have hh : Matrix.of (color A (rotate U X))=U*Matrix.of (color A X) := by
    rw [color_matrix,color_matrix];exact Matrix.mul_assoc ..
  exact (congrArg (fun Z : Matrix σ ι ℝ=>Z r i) hh).symm

end
end ConfidenceBalls.MultiGaussian
