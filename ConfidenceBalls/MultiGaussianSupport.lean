module

public import ConfidenceBalls.MultiGaussianRows
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A deterministic row rotation moves every column of an arbitrary
mean matrix into the same first block of fixed size. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix TraceGaussian
open scoped RealInnerProductSpace Matrix

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ρ]

theorem support_rotation (M : Matrix ρ ι ℝ) (h₀ m : ℕ) (hk : Fintype.card ι≤h₀)
    (hd : Fintype.card ρ=h₀+m) :
    ∃ U : Matrix (Fin h₀ ⊕ Fin m) ρ ℝ, U*Uᵀ=1 ∧ Uᵀ*U=1 ∧
      ∀ r j, (U*M) (Sum.inr r) j=0 := by
  classical
  let c (j : ι) := WithLp.toLp 2 (fun r=>M r j)
  let W := Submodule.span ℝ (range c)
  let r := Module.finrank ℝ W
  have hr : r≤h₀ := (finrank_range_le_card (R := ℝ) c).trans hk
  let e (i : Fin r) : Fin h₀ ⊕ Fin m := Sum.inl (Fin.castLE hr i)
  have he : Function.Injective e := Sum.inl_injective.comp (Fin.castLE_injective hr)
  let bw := stdOrthonormalBasis ℝ W
  let v (i : Fin r) : E ρ := bw i
  let v' := Function.extend e v (fun _=>0)
  have hv (i : Fin r) : v' (e i)=v i := he.extend_apply ..
  have horth : Orthonormal ℝ ((range e).domRestrict v') := by
    rw [orthonormal_iff_ite]
    rintro ⟨_,⟨i,rfl⟩⟩ ⟨_,⟨j,rfl⟩⟩
    change ⟪v' (e i),v' (e j)⟫=if _ then _ else _
    rw [hv,hv,show ⟪v i,v j⟫=if i=j then 1 else 0 from bw.inner_eq_ite i j]
    split_ifs with h h' h'
    · rfl
    · exact (h' (Subtype.ext (congrArg e h))).elim
    · exact (h (he (Subtype.ext_iff.mp h'))).elim
    · rfl
  have hcard : Module.finrank ℝ (E ρ)=Fintype.card (Fin h₀ ⊕ Fin m) := by
    simp [hd]
  obtain ⟨b,hb⟩:=Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
  have hbw (i : Fin r) : b (e i)=v i := (hb _ (mem_range_self i)).trans (hv i)
  let U : Matrix (Fin h₀ ⊕ Fin m) ρ ℝ := fun i j=>b i j
  have hR : U*Uᵀ=1 := by
    ext i j
    calc
      _=⟪b j,b i⟫ := rfl
      _=_ := by rw [b.inner_eq_ite,Matrix.one_apply];split_ifs <;> simp_all
  have hL : Uᵀ*U=1 := by
    ext i j
    have hc := b.sum_inner_mul_inner (EuclideanSpace.basisFun ρ ℝ i) (EuclideanSpace.basisFun ρ ℝ j)
    have hz (v : E ρ) : ⟪EuclideanSpace.basisFun ρ ℝ i,v⟫=v i := by rw [real_inner_comm,EuclideanSpace.inner_basisFun_real]
    simp only [hz,EuclideanSpace.inner_basisFun_real] at hc
    change ∑k, b k i*b k j=_
    simpa [EuclideanSpace.basisFun_apply,Matrix.one_apply,eq_comm] using hc
  refine ⟨U,hR,hL,?_⟩
  intro t j
  let x : W := ⟨c j,Submodule.subset_span (mem_range_self j)⟩
  have hc : ∑ i,bw.repr x i • v i=(x : E ρ) := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using congrArg (fun z:W=>(z:E ρ)) (bw.sum_repr x)
  change ⟪(x:E ρ),b (Sum.inr t)⟫=0
  rw [← hc,sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  rw [real_inner_smul_left,← hbw,b.inner_eq_ite]
  simp [e]

end
end ConfidenceBalls.MultiGaussian
