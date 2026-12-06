module

public import ConfidenceBalls.GaussianFaceGLS

/-! Changing coordinates by adding a multiple of the trusted study to
each auxiliary preserves the full face cost, including the trace penalty
on its reliable coordinates. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix MultiGaussian

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shear (ι : Type*) [DecidableEq ι] (s : ℝ) : Full ι
  | none,none=>1
  | none,some _=>0
  | some _,none=>s
  | some i,some j=>if i=j then 1 else 0

def sheared (s : ℝ) (S : Full ι) := shear ι s*S*(shear ι s)ᵀ

theorem undo_shear (s : ℝ) : shear ι (-s)*shear ι s=1 := by
  ext i j;cases i <;> cases j <;> simp [Matrix.mul_apply,Fintype.sum_option,shear,Matrix.one_apply]

theorem shear_det (s : ℝ) : IsUnit (shear ι s).det := by
  apply isUnit_of_mul_isUnit_right (x := (shear ι (-s)).det)
  rw [← Matrix.det_mul,undo_shear,Matrix.det_one]
  exact isUnit_one

theorem injective_shear (s : ℝ) : Function.Injective (shear ι s).vecMul :=
  Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (shear_det s))

theorem undo_sheared (s : ℝ) (S : Full ι) : sheared (-s) (sheared s S)=S := by
  have he:=undo_shear (ι := ι) s
  have ht : (shear ι s)ᵀ*(shear ι (-s))ᵀ=1 := by rw [← Matrix.transpose_mul,he,Matrix.transpose_one]
  unfold sheared
  calc
    _ = (shear ι (-s)*shear ι s)*S*((shear ι s)ᵀ*(shear ι (-s))ᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [he,ht,one_mul,mul_one]

theorem design_sheared (s : ℝ) (S : Full ι) (I : Finset ι) :
    design (sheared s S) I=sheared s (design S I) := by
  ext i j;cases i <;> cases j <;>
    simp [sheared,design,Matrix.mul_apply,Fintype.sum_option,incl,shear]

theorem sheared_sub (s : ℝ) (S T : Full ι) : sheared s S-sheared s T=sheared s (S-T) := by
  simp only [sheared,Matrix.mul_sub,Matrix.sub_mul]

theorem shear_trace (s : ℝ) (G V : Full ι) :
    ((sheared s G)⁻¹*sheared s V).trace=(G⁻¹*V).trace := by
  let A:=shear ι s
  have hA : IsUnit A.det := shear_det s
  have ht : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  change (((A*G*Aᵀ)⁻¹)*(A*V*Aᵀ)).trace=_
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  have he : (Aᵀ)⁻¹*(G⁻¹*A⁻¹)*(A*V*Aᵀ)=(Aᵀ)⁻¹*(G⁻¹*V)*Aᵀ := by
    calc
      _ = (Aᵀ)⁻¹*(G⁻¹*((A⁻¹*A)*V))*Aᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hA,one_mul]
  rw [he,Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ht,one_mul]

theorem shear_accept (s : ℝ) (I : Finset ι) {G S : Full ι} (hG : G.PosDef)
    {τ c : ℝ} (hτ : 0<τ) (h : jointAccept (incl I) G τ c S) :
    jointAccept (incl I) (sheared s G) τ c (sheared s S) := by
  obtain ⟨T,ht,hv,hc⟩:=h
  have hi:=injective_shear (ι := ι) s
  refine ⟨sheared s T,congruence_posDef ht hi,?_,?_⟩
  · rw [sheared_sub]
    simpa only [sheared,conjTranspose_eq_transpose_of_trivial] using hv.mul_mul_conjTranspose_same (shear ι s)
  · change wishartCost τ (sheared s G) (sheared s T)+((design (sheared s G) I)⁻¹*design (sheared s S-sheared s T) I).trace/2≤c
    rw [sheared_sub,design_sheared,design_sheared,shear_trace]
    exact (add_le_add (cost_contrast hG ht _ hi hτ) le_rfl).trans hc

theorem shear_accept_iff (s : ℝ) (I : Finset ι) {G S : Full ι} (hG : G.PosDef)
    {τ c : ℝ} (hτ : 0<τ) : jointAccept (incl I) (sheared s G) τ c (sheared s S) ↔ jointAccept (incl I) G τ c S := by
  refine ⟨fun h=>?_,shear_accept s I hG hτ⟩
  have hD : (sheared s G).PosDef:=congruence_posDef hG (injective_shear s)
  have hi:=shear_accept (-s) I hD hτ h
  simpa only [undo_sheared] using hi

theorem minus_one_shear (S : Full ι) : sheared (-1) S=diffCov S := rfl

end
end ConfidenceBalls.MultiFace
