module

public import ConfidenceBalls.RawObserved
public import ConfidenceBalls.Sufficiency

/-! Exact reconstruction of iid Gaussian rows in physical units from the
single reference Gaussian, including the total sample size. Reconstruction
may use the covariance factor but never the location. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set ConfidenceBalls.Transfer
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

theorem standard_sample_average {d n : ℕ} (hn : 0<n) :
    sumLaw (stdGaussian (V d)) n (1/(n:ℝ))=(stdGaussian (V d)).map (fun x => (1/√(n:ℝ)) • x) := by
  let G := stdGaussian (V d)
  let N := (n:ℝ)
  have hn' : 0<N := by dsimp [N];exact_mod_cast hn
  apply Measure.ext_of_charFun
  funext t
  have H := tilt_sum_char G n (1/N) 0 t
  simp only [smul_zero,tilt,inner_zero_right,tilted_const] at H
  rw [H,charFun_map_smul,charFun_stdGaussian,charFun_stdGaussian,← Complex.exp_nat_mul]
  congr 1
  have he : N*(‖(1/N) • t‖^2)=‖(1/√N) • t‖^2 := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hn'),
      abs_of_pos (one_div_pos.mpr (sqrt_pos.2 hn')),mul_pow,mul_pow,div_pow,div_pow,sq_sqrt hn'.le]
    field_simp [hn'.ne']
  have hc := congrArg (fun r : ℝ => (r:ℂ)) he
  push_cast at hc
  change (n:ℂ)*(-((‖(1/N) • t‖:ℝ):ℂ)^2/2)= -((‖(1/√N) • t‖:ℝ):ℂ)^2/2
  dsimp [N] at hc ⊢
  linear_combination -(1/2:ℂ)*hc

def whiteRows {d : ℕ} (n : ℕ) (m : V d) :=
  (stdGaussian (Rows (Fin n) (V d))).map (repeatRow m+·)

theorem whiteRows_draws {d : ℕ} (n : ℕ) (m : V d) :
    whiteRows n m=(iidLaw (stdGaussian (V d)) n).map (fun z => WithLp.toLp 2 (fun i => m+z i)) := by
  rw [whiteRows,← iid_rows_stdGaussian,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem white_mean {d n : ℕ} (hn : 0<n) (m : V d) :
    (whiteRows n m).map sampleMean=physicalReference m (.id ℝ (V d)) n := by
  rw [whiteRows_draws,Measure.map_map (by unfold sampleMean;fun_prop) (by fun_prop),physicalReference]
  let f (z : V d) := m+z
  let g (z : V d) := (1/√(n:ℝ)) • z
  have hf : Measurable f := measurable_const.add measurable_id
  have hg : Measurable g := measurable_id.const_smul (1/√(n:ℝ))
  have hid : (fun z : V d => m+(1/√(n:ℝ)) • (ContinuousLinearMap.id ℝ (V d)) z)=f ∘ g := rfl
  rw [hid,← Measure.map_map hf hg,← standard_sample_average hn,sumLaw,Measure.map_map hf (by fun_prop)]
  congr 1;funext x
  change ((Fintype.card (Fin n):ℕ):ℝ)⁻¹ • (∑i,(m+x i))=m+(1/(n:ℝ)) • ∑i,x i
  rw [Fintype.card_fin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
    smul_add,smul_smul,inv_mul_cancel₀ (by exact_mod_cast hn.ne'),one_smul,one_div]

theorem whiteRows_physical {d n : ℕ} (F : V d≃L[ℝ] V d) (m : V d) :
    (whiteRows n (F.symm m)).map (fun z : Rows (Fin n) (V d) => fun i => F (z i))=
      iidLaw ((stdGaussian (V d)).map (fun x => m+F x)) n := by
  rw [whiteRows_draws,Measure.map_map (by fun_prop) (by fun_prop),iidLaw_map _ _ _ (by fun_prop)]
  congr 1;funext z i
  change F (F.symm m+z i)=_
  rw [map_add,F.apply_symm_apply]

theorem physical_reconstruction {d n : ℕ} (hn : 0<n) (F : V d≃L[ℝ] V d) :
    ∃ K : Kernel (V d) (Fin n→V d),IsMarkovKernel K ∧ ∀m : V d,
      K ∘ₘ physicalReference m F.toContinuousLinearMap n=iidLaw ((stdGaussian (V d)).map (fun x => m+F x)) n := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let R := Rows (Fin n) (V d)
  let f (z : V d) := (repeatRow (I := Fin n) (F.symm z))
  let g (z : R) (i : Fin n) := F (z i)
  have hf : Measurable f := by dsimp [f,repeatRow];fun_prop
  have hg : Measurable g := by dsimp [g,R];fun_prop
  let K := Kernel.deterministic g hg ∘ₖ (restoreProjection (repeatedMeans (Fin n) (V d)) ∘ₖ Kernel.deterministic f hf)
  refine ⟨K,inferInstance,?_⟩
  intro m
  have hmap : (physicalReference m F.toContinuousLinearMap n).map F.symm=physicalReference (F.symm m) (.id ℝ (V d)) n := by
    rw [physicalReference,physicalReference,Measure.map_map F.symm.continuous.measurable (by fun_prop)]
    congr 1;funext x
    change F.symm (m+(1/√(n:ℝ)) • F x)=F.symm m+(1/√(n:ℝ)) • x
    rw [map_add,map_smul,F.symm_apply_apply]
  have hrep : Measurable (repeatRow (I := Fin n) (V := V d)) := by unfold repeatRow;fun_prop
  have hr : restoreProjection (repeatedMeans (Fin n) (V d)) ∘ₘ ((physicalReference m F.toContinuousLinearMap n).map f)=whiteRows n (F.symm m) := by
    change restoreProjection _ ∘ₘ ((physicalReference m F.toContinuousLinearMap n).map (repeatRow ∘ F.symm))=_
    rw [← Measure.map_map hrep F.symm.continuous.measurable,hmap,← white_mean hn,Measure.map_map hrep (by unfold sampleMean;fun_prop)]
    exact restore_sample_mean (F.symm m)
  dsimp only [K]
  rw [← Measure.comp_assoc,← Measure.comp_assoc,Measure.deterministic_comp_eq_map hf,hr,Measure.deterministic_comp_eq_map hg]
  exact whiteRows_physical F m

end
end ConfidenceBalls.Raw
