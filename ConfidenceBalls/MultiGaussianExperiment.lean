module

public import ConfidenceBalls.MultiGaussianSupport
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Reconstruction of Gaussian observations with arbitrary deterministic
row means from independent centered rows and a fixed-dimensional normal
block. The reconstruction is injective, so measure bounds also apply to
sets described by existence of continuous matrix factors. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory TraceGaussian
open scoped ENNReal Matrix

noncomputable section

variable {ι ρ σ η : Type*} [Fintype ι] [Fintype ρ] [Fintype σ] [Fintype η]
  [DecidableEq ι] [DecidableEq ρ] [DecidableEq σ] [DecidableEq η]

def observedRow (m : ι→ℝ) (G : Matrix ι ι ℝ) : Measure (ι→ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 m) G).map WithLp.ofLp

def observed (G : Matrix ι ι ℝ) (M : ρ→ι→ℝ) : Measure (ρ→ι→ℝ) :=
  Measure.pi (fun r => observedRow (M r) G)

instance (m : ι→ℝ) (G : Matrix ι ι ℝ) : IsProbabilityMeasure (observedRow m G) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))
instance (G : Matrix ι ι ℝ) (M : ρ→ι→ℝ) : IsProbabilityMeasure (observed G M) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

omit [DecidableEq ρ] in
theorem shift_rows (G : Matrix ι ι ℝ) (M : ρ→ι→ℝ) :
    MeasurePreserving (fun X=>M+X) (rows ρ G) (observed G M) := by
  apply measurePreserving_pi (ν := fun r=>observedRow (M r) G) (fun _=>row G) _ (f := fun i x=>M i+x)
  intro r
  let m := WithLp.toLp 2 (M r)
  have he := translate (0 : E ι) m G
  rw [add_zero] at he
  refine ⟨by fun_prop,?_⟩
  rw [row,observedRow,Measure.map_map (by fun_prop) (by fun_prop),show WithLp.toLp 2 (M r)=m from rfl,← he.map_eq,
    Measure.map_map (by fun_prop) he.measurable]
  rfl

def assemble (A : Matrix ι ι ℝ) (p : (ρ→ι→ℝ) × (η×ι→ℝ)) : (η⊕ρ)→ι→ℝ :=
  Sum.elim (color A (unflatten p.2)) p.1

omit [DecidableEq ρ] [DecidableEq η] in
theorem assemble_law (A : Matrix ι ι ℝ) :
    MeasurePreserving (assemble (ρ := ρ) (η := η) A) (splitLaw ρ (η×ι) (A*Aᵀ)) (rows (η⊕ρ) (A*Aᵀ)) := by
  have ht := (color_rows (ρ := η) A).comp unflatten_white
  have hp := (ht.prod (MeasurePreserving.id (rows ρ (A*Aᵀ)))).comp
    (Measure.measurePreserving_swap (μ := rows ρ (A*Aᵀ)) (ν := noiseLaw (η×ι)))
  exact (measurePreserving_sumPiEquivProdPi_symm (fun _ : η⊕ρ=>row (A*Aᵀ))).comp hp

def generate (U : Matrix (η⊕ρ) σ ℝ) (A : Matrix ι ι ℝ) (M : σ→ι→ℝ)
    (p : (ρ→ι→ℝ) × (η×ι→ℝ)) := M+rotate Uᵀ (assemble A p)

theorem generate_law {G : Matrix ι ι ℝ} (hG : G.PosDef) {A : Matrix ι ι ℝ} (hA : A*Aᵀ=G)
    {U : Matrix (η⊕ρ) σ ℝ} (hL : Uᵀ*U=1) (M : σ→ι→ℝ) :
    MeasurePreserving (generate U A M) (splitLaw ρ (η×ι) G) (observed G M) := by
  have h := assemble_law (ρ := ρ) (η := η) A
  rw [hA] at h
  exact (shift_rows G M).comp ((rotate_rows hG Uᵀ (by rwa [transpose_transpose])).comp h)

omit [DecidableEq ι] [DecidableEq σ] in
theorem rotate_generate {U : Matrix (η⊕ρ) σ ℝ} (hR : U*Uᵀ=1) (A : Matrix ι ι ℝ)
    (M : σ→ι→ℝ) (p : (ρ→ι→ℝ) × (η×ι→ℝ)) :
    rotate U (generate U A M p) = rotate U M + assemble A p := by
  change U*(Matrix.of M+Uᵀ*Matrix.of (assemble A p))=U*Matrix.of M+Matrix.of (assemble A p)
  rw [Matrix.mul_add,← Matrix.mul_assoc,hR,Matrix.one_mul]

omit [DecidableEq σ] in
theorem generate_injective {U : Matrix (η⊕ρ) σ ℝ} (hR : U*Uᵀ=1) {A : Matrix ι ι ℝ} (hA : A.det≠0)
    (M : σ→ι→ℝ) : Function.Injective (generate U A M) := by
  intro p q hh
  have he := congrArg (rotate U) hh
  rw [rotate_generate hR,rotate_generate hR] at he
  have h := add_left_cancel he
  apply Prod.ext
  · funext r
    exact congrFun h (Sum.inr r)
  · funext z
    have ht : A *ᵥ unflatten p.2 z.1=A *ᵥ unflatten q.2 z.1 := congrFun h (Sum.inl z.1)
    exact congrFun (mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)) ht) z.2

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
theorem scatter_matrix (X : ρ→ι→ℝ) : scatter X=(Matrix.of X)ᵀ*Matrix.of X := by
  ext i j;rw [scatter_entry];rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
theorem scatter_rotate {U : Matrix ρ σ ℝ} (hL : Uᵀ*U=1) (X : σ→ι→ℝ) :
    scatter (rotate U X)=scatter X := by
  rw [scatter_matrix,scatter_matrix]
  change (U*Matrix.of X)ᵀ*(U*Matrix.of X)=(Matrix.of X)ᵀ*Matrix.of X
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,hL,Matrix.one_mul]

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] [DecidableEq η] in
theorem scatter_split (X : (η⊕ρ)→ι→ℝ) :
    scatter X=scatter (fun r=>X (Sum.inl r))+scatter (fun r=>X (Sum.inr r)) := by
  ext i j
  simp only [Matrix.add_apply,scatter_entry,Fintype.sum_sum_type]

end
end ConfidenceBalls.MultiGaussian
