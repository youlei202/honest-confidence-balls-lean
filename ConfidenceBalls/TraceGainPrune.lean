module

public import ConfidenceBalls.TraceGainProjection
public import ConfidenceBalls.TraceGainSpectral
public import ConfidenceBalls.TraceQuantileBenchmark
public import ConfidenceBalls.TraceExperiment

/-! The entropy equation bounds the number of near-pole eigenvalues.
Pruning these target modes in diagnostic space preserves most of the
regression trace uniformly in the eigenspaces and the dimensions. -/

@[expose] public section

namespace ConfidenceBalls.TraceGain

open Set Real Matrix TraceGaussian TraceQuantile TraceExperiment TraceEnvelope
open scoped ENNReal RealInnerProductSpace Matrix

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem large_factor {v : ℝ} (hv : 4≤v) :
    v/8 ≤ Radial.energy 1 0 v/2 := by
  have hp : 0<v := by linarith
  have hl := log_le_sub_one_of_pos (show 0<v/2 by positivity)
  have hl' := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  rw [log_div hp.ne' (by norm_num)] at hl
  dsimp [Radial.energy]
  linarith

omit [DecidableEq ι] in
theorem bad_count (a : ι → ℝ) {h M L : ℝ} (hM : 4≤M) (hh : admissible a h)
    (he : energy a 0 h=L) :
    let s := Finset.univ.filter (fun i=>M<factor a h i)
    (s.card : ℝ)*M ≤ 8*L := by
  let s := Finset.univ.filter (fun i=>M<factor a h i)
  have hc : ∑ i ∈ s, M/8 ≤ ∑i, Radial.energy 1 0 (factor a h i)/2 := by
    apply (Finset.sum_le_sum (g := fun i=>Radial.energy 1 0 (factor a h i)/2) ?_).trans
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by
        have hpos := factor_pos hh.2 i
        have hlog := log_le_sub_one_of_pos hpos
        dsimp [Radial.energy]
        linarith)
    · intro i hi
      have hi' : M<factor a h i := (Finset.mem_filter.mp hi).2
      exact (by linarith : M/8 ≤ factor a h i/8).trans (large_factor (hM.trans hi'.le))
  have hs : ∑ i, Radial.energy 1 0 (factor a h i)/2=L := by simpa [energy] using he
  rw [hs] at hc
  change (s.card:ℝ)*M≤8*L
  simp only [Finset.sum_const,nsmul_eq_mul] at hc
  linarith

theorem tilted_projection {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ)
    (total : Matrix ι ι ℝ) (htotal : total.PosSemidef) (heq : total=C+K*Kᵀ)
    {h M L : ℝ} (hM : 4≤M) (hh : admissible htotal.isHermitian.eigenvalues h)
    (he : energy htotal.isHermitian.eigenvalues 0 h=L) :
    ∃ Q : Matrix κ κ ℝ, Qᵀ=Q ∧ Q*Q=Q ∧
      (∀ (x : E κ) i, M<factor htotal.isHermitian.eigenvalues h i →
        mat (htotal.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ (mat (K*Q) x) i=0) ∧
      (K*Kᵀ).trace-‖mat total‖*(8*L/M)≤((K*Q)*(K*Q)ᵀ).trace := by
  let a := htotal.isHermitian.eigenvalues
  let s := Finset.univ.filter (fun i=>M<factor a h i)
  let U : Matrix ι ι ℝ := htotal.isHermitian.eigenvectorUnitary
  have hc : (s.card:ℝ)*M≤8*L := bad_count a hM hh he
  have hc' : (s.card:ℝ)≤8*L/M := (le_div_iff₀ (by linarith)).mpr hc
  obtain ⟨Q,hT,hP,hU,htr⟩ := prune_rows_scaled U K s (t := √‖mat total‖) (by rw [heq];exact regression_bound hC K)
  rw [sq_sqrt (norm_nonneg _)] at htr
  exact ⟨Q,hT,hP,fun x i hi=>hU x i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),
    by linarith [mul_le_mul_of_nonneg_left hc' (norm_nonneg (mat total))]⟩

/-- The selected diagnostic has no greater trace or operator norm than
the trusted covariance. -/
theorem pruned_bounds {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ)
    {Q : Matrix κ κ ℝ} (hT : Qᵀ=Q) (hP : Q*Q=Q) :
    let S := (K*Q)*(K*Q)ᵀ
    let total := C+K*Kᵀ
    S.trace ≤ total.trace ∧ ‖mat S‖ ≤ ‖mat total‖ := by
  let S := (K*Q)*(K*Q)ᵀ
  let total := C+K*Kᵀ
  let V := 1-Q
  have hv : Vᵀ=V := by simp [V,transpose_sub,hT]
  have hp : V*V=V := by simp [V,sub_mul,mul_sub,hP]
  have hid : (K*Q)*(K*Q)ᵀ+(K*V)*(K*V)ᵀ=K*Kᵀ := by
    simp only [transpose_mul,hT,hv,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q,← Matrix.mul_assoc V,hP,hp,← Matrix.mul_add,← Matrix.add_mul]
    simp [V]
  constructor
  · have hs := (gram_nonneg (K*V)).trace_nonneg
    change S.trace≤(C+K*Kᵀ).trace
    rw [← hid,Matrix.trace_add,Matrix.trace_add]
    linarith [hC.trace_nonneg]
  · change ‖mat S‖≤‖mat total‖
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have hc := (projection_contract Q hT hP (mat Kᵀ x)).trans (regression_transpose hC K x)
    have h := (regression_bound hC K (mat Q (mat Kᵀ x))).trans (mul_le_mul_of_nonneg_left hc (sqrt_nonneg _))
    dsimp only [total]
    change ‖mat ((K*Q)*(K*Q)ᵀ) x‖≤_
    rw [transpose_mul,hT,Matrix.mul_assoc,← Matrix.mul_assoc Q,hP,mat_mul,mat_mul]
    simpa only [← mul_assoc,mul_self_sqrt (norm_nonneg _)] using h

end
end ConfidenceBalls.TraceGain
