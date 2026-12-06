module

public import ConfidenceBalls.TraceGainMoment
public import ConfidenceBalls.TraceQuantileTilt

/-! Spectral exponential moments in physical coordinates. An admissible
tilt charges displacement in each eigendirection by the corresponding
resolvent eigenvalue. The centered term is an ordinary log determinant. -/

@[expose] public section

namespace ConfidenceBalls.TraceGain

open Set Real Matrix TraceGaussian TraceQuantile MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem coordinate_penalty {l z h : ℝ} (hl : 0≤l) (hd : 0<1-2*h*l) :
    h*(if l=0 then z^2 else 0)+(1/(1-2*h*l)-1)*(z/√l)^2/2=h*(1-2*h*l)⁻¹*z^2 := by
  by_cases hz : l=0
  · simp [hz]
  · simp only [ite_eq_right hz,mul_zero,zero_add,div_pow,sq_sqrt hl]
    field_simp [hd.ne',hz]
    ring

omit [DecidableEq ι] in
private theorem penalty_sum (v z : ι → ℝ) (h : ℝ) (hv : ∀ i, 0≤v i) (hd : ∀ i, 0<1-2*h*v i) :
    h*(∑ i, if v i=0 then (z i)^2 else 0)+Spectral.logMoment v (fun i => z i/√(v i)) h =
      Spectral.logMoment v 0 h+h*∑ i, factor v h i*(z i)^2 := by
  simp only [Spectral.logMoment,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,zero_div,add_zero,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have := coordinate_penalty (z := z i) (hv i) (hd i)
  unfold factor
  linarith

theorem spectral_moment {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (m : E ι) {h : ℝ}
    (hd : ∀ i, 0<1-2*h*hC.isHermitian.eigenvalues i) :
    let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
    let a := hC.isHermitian.eigenvalues
    moment (multivariateGaussian m C) h = ENNReal.ofReal
      (exp (Spectral.logMoment a 0 h+h*∑ i, factor a h i*(mat Uᵀ m i)^2)) := by
  let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
  let a := hC.isHermitian.eigenvalues
  let z := mat Uᵀ m
  let β (i : ι) := z i/√(a i)
  let b := ∑i, if a i=0 then (z i)^2 else 0
  let f (x : ℝ) := ENNReal.ofReal (exp (h*x))
  have mf : Measurable f := by dsimp [f]; fun_prop
  have he : (multivariateGaussian m C).map (fun y=>‖y‖^2) = (GaussianNorm.law β).map
      (fun y => b+Spectral.squared a y) := normSq_law_explicit hC m
  have hM := Spectral.moment a β hd
  have hi : Integrable (fun y => exp (h*Spectral.squared a y)) (GaussianNorm.law β) := by
    by_contra hn
    rw [integral_undef hn] at hM
    exact (exp_pos _).ne' hM.symm
  have hf (y : ι → ℝ) : f (b+Spectral.squared a y) =
      ENNReal.ofReal (exp (h*b))*ENNReal.ofReal (exp (h*Spectral.squared a y)) := by
    simp [f,mul_add,exp_add,ENNReal.ofReal_mul (exp_nonneg _)]
  change (∫⁻ y, f (‖y‖^2) ∂multivariateGaussian m C)=_
  rw [← lintegral_map mf (by fun_prop),he,lintegral_map mf (by unfold Spectral.squared; fun_prop)]
  simp_rw [hf]
  rw [lintegral_const_mul _ (by unfold Spectral.squared; fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun y => exp_nonneg _)),hM,
    ← ENNReal.ofReal_mul (exp_nonneg _),← exp_add]
  exact congrArg (fun t => ENNReal.ofReal (exp t)) (penalty_sum a z h hC.eigenvalues_nonneg hd)

theorem centered_moment {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {h : ℝ}
    (hd : ∀ i, 0<1-2*h*hC.isHermitian.eigenvalues i) :
    moment (multivariateGaussian 0 C) h=ENNReal.ofReal (exp (Spectral.logMoment hC.isHermitian.eigenvalues 0 h)) := by
  simpa using spectral_moment hC (0 : E ι) hd

theorem centered_logDet {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {h : ℝ}
    (hd : ∀ i, 0<1-2*h*hC.isHermitian.eigenvalues i) :
    Spectral.logMoment hC.isHermitian.eigenvalues 0 h =
      -log (Matrix.det (1-(2*h) • C))/2 := by
  let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
  let a := hC.isHermitian.eigenvalues
  have ht : Uᵀ*U=1 := unitary_left hC
  have hur : U*Uᵀ=1 := unitary_right hC
  have hf : C = U * diagonal a * Uᵀ := spectral_factor hC
  have hm : 1-(2*h) • C = U*diagonal (fun i=>1-2*h*a i)*Uᵀ := by
    have hg : diagonal (fun i=>1-2*h*a i) = (1 : Matrix ι ι ℝ)-(2*h) • diagonal a := by
      rw [← diagonal_one,← diagonal_smul,← diagonal_sub]
      rfl
    rw [hg,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hur,Matrix.mul_smul,Matrix.smul_mul,hf]
  rw [hm,det_mul_comm,← Matrix.mul_assoc,ht,Matrix.one_mul,det_diagonal,log_prod (fun i _ => (hd i).ne')]
  simp [Spectral.logMoment]
  rw [← Finset.sum_div,Finset.sum_neg_distrib]

/-- At every common admissible tilt, covariance removal improves the
log-determinant cost by at least the trace of the removed covariance
times the tilt. -/
theorem determinant_saving {C R : Matrix ι ι ℝ} (hC : C.PosSemidef) (hR : R.PosSemidef) {h : ℝ}
    (hc : ∀ i, 0<1-2*h*hC.isHermitian.eigenvalues i)
    (hs : ∀ i, 0<1-2*h*(hC.add hR).isHermitian.eigenvalues i) :
    h*R.trace-log (det (1-(2*h) • C))/2 ≤ -log (det (1-(2*h) • (C+R)))/2 := by
  have hb := remove_covariance (0 : E ι) hC hR h
  rw [centered_moment hC hc,centered_moment (hC.add hR) hs,← ENNReal.ofReal_mul (exp_nonneg _),
    ← exp_add, ENNReal.ofReal_le_ofReal_iff (exp_pos _).le,exp_le_exp,
    centered_logDet hC hc,centered_logDet (hC.add hR) hs] at hb
  linarith

theorem supported_moment {C R : Matrix ι ι ℝ} (hC : C.PosSemidef) (hR : R.PosSemidef)
    (m : E ι) {h M : ℝ} (hh : admissible (hC.add hR).isHermitian.eigenvalues h)
    (hs : ∀ i, M < factor (hC.add hR).isHermitian.eigenvalues h i →
      mat ((hC.add hR).isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ m i=0) :
    moment (multivariateGaussian m C) h ≤
      ENNReal.ofReal (exp (Spectral.logMoment (hC.add hR).isHermitian.eigenvalues 0 h
        -h*R.trace+h*M*‖m‖^2)) := by
  let U : Matrix ι ι ℝ := (hC.add hR).isHermitian.eigenvectorUnitary
  let a := (hC.add hR).isHermitian.eigenvalues
  let z := mat Uᵀ m
  have hz : ‖z‖=‖m‖ := unitary_norm Uᵀ (by rw [transpose_transpose]; exact unitary_right (hC.add hR)) m
  have hc : ∑ i, factor a h i*(z i)^2 ≤ M*‖m‖^2 := by
    rw [← hz,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hw : factor a h i ≤ M
    · exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    · have hzi : z i=0 := hs i (lt_of_not_ge hw)
      simp [hzi]
  have hb := remove_covariance m hC hR h
  rw [spectral_moment (hC.add hR) m hh.2] at hb
  let w := ENNReal.ofReal (exp (h*R.trace))
  have hw : w≠0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have ht : w≠⊤ := ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_iff_right hw ht).mp
  exact hb.trans (by
    dsimp only [w]
    rw [← ENNReal.ofReal_mul (exp_nonneg _),← exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    change Spectral.logMoment a 0 h+h*∑ i, factor a h i*(z i)^2 ≤ _
    linarith [mul_le_mul_of_nonneg_left hc hh.1.le])

end
end ConfidenceBalls.TraceGain
