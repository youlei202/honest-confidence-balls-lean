module

public import ConfidenceBalls.ShiftedGaussianRows

/-! Conditional comparison of arbitrary measurable tests under different
Gaussian means and covariance matrices. The random linear part of the
log-likelihood is controlled at its exact variance. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory TraceGaussian
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

theorem projected_row {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (v : ι → ℝ) :
    MeasurePreserving (fun x : ι → ℝ => v ⬝ᵥ x) (row T) (gaussianReal 0 (Gram.loss T v).toNNReal) := by
  let u := WithLp.toLp 2 v
  let μ := multivariateGaussian (0:E ι) T
  let l := innerSL ℝ u
  have hh : (fun x : E ι => v ⬝ᵥ ⇑x)=l := by
    funext x
    simp [l,u,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  have hv : Var[l;μ]=Gram.loss T v := by
    change Var[fun x : E ι => ⟪u,x⟫;μ]=_
    rw [← covarianceBilin_self IsGaussian.memLp_two_id,covarianceBilin_multivariateGaussian hT]
    rfl
  refine ⟨by unfold dotProduct;fun_prop,?_⟩
  rw [row,Measure.map_map (by unfold dotProduct;fun_prop) (by fun_prop)]
  change μ.map (fun x : E ι => v ⬝ᵥ ⇑x)=_
  have hmean : (∫ x, l x ∂μ)=l (∫ x,x ∂μ) := l.integral_comp_id_comm IsGaussian.integrable_id
  rw [hh,IsGaussian.map_eq_gaussianReal,hv,hmean]
  simp [μ]

def linearSum (v : Matrix ρ ι ℝ) : (ρ → ι → ℝ) → ℝ := ∑ r,fun Z => v r ⬝ᵥ Z r

private theorem projected_L2 {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (v : ι → ℝ) :
    MemLp (fun x : ι → ℝ => v ⬝ᵥ x) 2 (row T) :=
  (IsGaussian.memLp_two_id (μ := gaussianReal 0 (Gram.loss T v).toNNReal)).comp_measurePreserving (projected_row hT v)

private theorem projected_mean {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (v : ι → ℝ) :
    ∫ x, v ⬝ᵥ x ∂row T=0 := by
  have h := projected_row hT v
  calc
    _ = ∫ y, y ∂(row T).map (fun x => v ⬝ᵥ x) := (integral_map h.measurable.aemeasurable (by fun_prop)).symm
    _ = _ := by rw [h.map_eq,integral_id_gaussianReal]

theorem linear_tail {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (v : Matrix ρ ι ℝ) {a : ℝ} (ha : 0<a) :
    (rows ρ T) {Z | a≤|linearSum v Z|} ≤ ENNReal.ofReal ((∑ r,Gram.loss T (v r))/a^2) := by
  let f (r : ρ) (x : ι → ℝ) := v r ⬝ᵥ x
  have hl r : MemLp (f r) 2 (row T) := projected_L2 hT (v r)
  have he (r : ρ) : MeasurePreserving (fun z : ρ → ι → ℝ => z r) (rows ρ T) (row T) :=
    measurePreserving_eval _ r
  have hi : MemLp (linearSum v) 2 (rows ρ T) := by
    rw [show linearSum v=(fun Z => ∑ r,v r ⬝ᵥ Z r) by funext Z;simp [linearSum]]
    simpa only [Function.comp_def,f] using
      (memLp_finsetSum Finset.univ (fun r _ => (hl r).comp_measurePreserving (he r)))
  have hm : ∫ Z,linearSum v Z ∂rows ρ T=0 := by
    change (∫ Z, (∑ r,fun z : ρ → ι → ℝ => f r (z r)) Z ∂rows ρ T)=0
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun r _ => (show Integrable (fun z : ρ → ι → ℝ => f r (z r)) (rows ρ T) from
        ((hl r).comp_measurePreserving (he r)).integrable (by norm_num)))]
    apply Finset.sum_eq_zero
    intro r _
    calc
      _ = ∫ x, f r x ∂(rows ρ T).map (fun z => z r) := (integral_map (he r).aemeasurable (by rw [(he r).map_eq]; exact (hl r).aestronglyMeasurable)).symm
      _ = 0 := by rw [(he r).map_eq]; exact projected_mean hT _
  have hvar (r : ρ) : Var[f r;row T]=Gram.loss T (v r) := by
    have hh := (projected_row hT (v r)).variance_fun_comp (f := id) (by fun_prop)
    simpa [f,variance_id_gaussianReal,Real.toNNReal_of_nonneg (Gram.loss_nonneg hT _)] using hh
  have hv : Var[linearSum v;rows ρ T]=∑ r,Gram.loss T (v r) := by
    have hh := variance_sum_pi (μ := fun _ : ρ => row T) (X := f) hl
    simpa only [linearSum,rows,hvar] using hh
  have hh := meas_ge_le_variance_div_sq hi ha
  simpa only [hm,sub_zero,hv] using hh

/-- An exponentially small test under all nominal parameters stays small
under the reference law whenever the likelihood ratio rarely exceeds its
allocated budget. This inequality includes randomized tests. -/
theorem transfer_log_test {α : Type*} [MeasurableSpace α] (P Q : Measure α) [IsProbabilityMeasure Q]
    (s : α → ℝ) (hs : Measurable s)
    (hQ : P.withDensity (fun x => ENNReal.ofReal (exp (s x)))=Q)
    (f : α → ℝ≥0∞) (hf : Measurable f) (h1 : ∀ x,f x≤1) (c : ℝ) :
    (∫⁻ x,f x ∂Q) ≤ ENNReal.ofReal (exp c)*(∫⁻ x,f x ∂P)+Q {x | c<s x} := by
  let A := {x | s x≤c}
  have hA : MeasurableSet A := measurableSet_le hs measurable_const
  rw [← lintegral_add_compl f hA]
  apply add_le_add
  · rw [← hQ,restrict_withDensity hA,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
    calc
      _ ≤ ∫⁻ x in A, ENNReal.ofReal (exp c)*f x ∂P :=
        setLIntegral_mono' hA (fun x hx => mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hx)) _)
      _ ≤ _ := by rw [lintegral_const_mul _ hf];exact mul_le_mul_right (setLIntegral_le_lintegral A f) _
  · calc
      _ ≤ ∫⁻ _ in Aᶜ, 1 ∂Q := lintegral_mono (fun x => h1 x)
      _ = _ := by
        rw [lintegral_const,Measure.restrict_apply_univ,one_mul]
        congr 1
        ext x
        change (¬ s x≤c) ↔ c<s x
        exact not_le

end
end ConfidenceBalls.MultiGaussian
