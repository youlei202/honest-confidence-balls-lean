module

public import ConfidenceBalls.TraceGaussianModel

/-! Noncentral quadratic concentration in the original coordinates of a
possibly singular covariance matrix. No condition is imposed on the mean. -/

@[expose] public section

namespace ConfidenceBalls.TraceGaussian

open MeasureTheory ProbabilityTheory Set Real Matrix
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def variance (C : Matrix ι ι ℝ) (m : E ι) := (C*C).trace+2*⟪m,mat C m⟫

private def coordMean (v z : ι → ℝ) (i : ι) := z i / √(v i)
private def nullMass (v z : ι → ℝ) := ∑ i, if v i=0 then (z i)^2 else 0
private def factor (U : Matrix ι ι ℝ) (v : ι → ℝ) := U*diagonal (fun i => √(v i))

private theorem factor_cov (U : Matrix ι ι ℝ) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    factor U v*(factor U v)ᵀ=U*diagonal v*Uᵀ := by
  have he : diagonal (fun i => √(v i))*diagonal (fun i => √(v i))=diagonal v := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_self_sqrt (hv i)
  rw [factor,transpose_mul,diagonal_transpose,← Matrix.mul_assoc,
    Matrix.mul_assoc U (diagonal _) (diagonal _),he]

private theorem centered_coords (β : ι → ℝ) :
    MeasurePreserving (fun x : ι → ℝ => WithLp.toLp 2 (fun i => x i-β i))
      (GaussianNorm.law β) (multivariateGaussian 0 (1:Matrix ι ι ℝ)) := by
  let f (x : ι → ℝ) (i : ι) := x i - β i
  have hf : MeasurePreserving f (GaussianNorm.law β) (GaussianNorm.law (0 : ι → ℝ)) := by
    refine measurePreserving_pi _ _ (f := fun i x => x-β i) ?_
    intro i
    exact ⟨by fun_prop,by simpa only [sub_eq_add_neg,add_neg_cancel,Pi.zero_apply] using
      gaussianReal_map_add_const (μ := β i) (v := 1) (-β i)⟩
  rw [multivariateGaussian_zero_one]
  exact (show MeasurePreserving (WithLp.toLp 2) (GaussianNorm.law (0 : ι → ℝ)) (stdGaussian (E ι)) from
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩).comp hf

private theorem spectral_trace_sq {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    (C*C).trace = ∑ i, (hC.isHermitian.eigenvalues i)^2 := by
  let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
  let v := hC.isHermitian.eigenvalues
  have h : C=U*diagonal v*Uᵀ := spectral_factor hC
  have hu : Uᵀ*U=1 := unitary_left hC
  have hsq : C*C=U*(diagonal v*diagonal v)*Uᵀ := by
    conv_lhs => rw [h]
    rw [show (U*diagonal v*Uᵀ)*(U*diagonal v*Uᵀ)=
      U*diagonal v*(Uᵀ*U)*diagonal v*Uᵀ by simp only [Matrix.mul_assoc],hu,mul_one,Matrix.mul_assoc U]
  rw [hsq,trace_mul_cycle,hu,one_mul,diagonal_mul_diagonal,trace_diagonal]
  simp [v,pow_two]

private theorem spectral_quad {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (m : E ι) :
    let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
    ⟪m,mat C m⟫ = ∑ i, hC.isHermitian.eigenvalues i*((mat Uᵀ m) i)^2 := by
  let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
  let v := hC.isHermitian.eigenvalues
  have h : C=U*diagonal v*Uᵀ := spectral_factor hC
  change ⟪m,mat C m⟫=∑ i, v i*(mat Uᵀ m i)^2
  conv_lhs => rw [h,mat_mul,mat_mul,← transpose_transpose U,← inner_mat]
  rw [inner_mat_comm]
  change (∑ i, mat Uᵀ m i * ((diagonal v) *ᵥ (mat Uᵀ m)) i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

theorem eigenvalue_le_norm {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (i : ι) :
    hC.isHermitian.eigenvalues i ≤ ‖mat C‖ := by
  let z := hC.isHermitian.eigenvectorBasis i
  have he : mat C z = hC.isHermitian.eigenvalues i • z := by
    exact congrArg (WithLp.toLp 2) (hC.isHermitian.mulVec_eigenvectorBasis i)
  have hz : ‖z‖=1 := hC.isHermitian.eigenvectorBasis.norm_eq_one i
  have h := (mat C).le_opNorm z
  rwa [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hC.eigenvalues_nonneg i),hz,mul_one,mul_one] at h

private theorem local_identities {l z y : ℝ} (hl : 0 ≤ l) :
    (z+√l*(y-z/√l))^2 = (if l=0 then z^2 else 0)+l*y^2 ∧
    (if l=0 then z^2 else 0)+l*(1+(z/√l)^2) = l+z^2 ∧
    l^2*(1+2*(z/√l)^2) = l^2+2*(l*z^2) := by
  by_cases h : l=0
  · simp [h]
  · have hs : 0 < √l := sqrt_pos.mpr (lt_of_le_of_ne hl (Ne.symm h))
    have hsq := sq_sqrt hl
    simp only [ite_eq_right h,zero_add]
    rw [mul_sub,mul_div_cancel₀ _ hs.ne',← add_sub_assoc,add_sub_cancel_left,mul_pow,hsq,div_pow,hsq]
    constructor
    · rfl
    · constructor <;> field_simp

omit [DecidableEq ι] in
private theorem mean_identity (v : ι → ℝ) (z : E ι) (hv : ∀ i, 0≤v i) :
    nullMass v z + TraceTails.mean v (coordMean v z) = ∑ i,v i + ‖z‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold nullMass TraceTails.mean
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => (local_identities (z := z i) (y := 0) (hv i)).2.1)

omit [DecidableEq ι] in
private theorem variance_identity (v : ι → ℝ) (z : E ι) (hv : ∀ i, 0≤v i) :
    TraceTails.varianceTerm v (coordMean v z) = (∑ i,(v i)^2)+2*∑ i,v i*(z i)^2 := by
  unfold TraceTails.varianceTerm
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => (local_identities (z := z i) (y := 0) (hv i)).2.2)

private def realize (m : E ι) (U : Matrix ι ι ℝ) (v : ι → ℝ) (x : ι → ℝ) : E ι :=
  m + mat (factor U v) (WithLp.toLp 2 (fun i => x i-coordMean v (mat Uᵀ m) i))

set_option maxHeartbeats 1200000 in
private theorem realize_law {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (m : E ι) :
    let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
    let v := hC.isHermitian.eigenvalues
    MeasurePreserving (realize m U v) (GaussianNorm.law (coordMean v (mat Uᵀ m))) (multivariateGaussian m C) := by
  let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
  let v := hC.isHermitian.eigenvalues
  let K := factor U v
  have hK : K*Kᵀ=C := (factor_cov U v hC.eigenvalues_nonneg).trans (spectral_factor hC).symm
  have he := (unit_linear_image K (0 : E ι)).comp (centered_coords (coordMean v (mat Uᵀ m)))
  rw [hK,map_zero] at he
  have hg := (translate (0 : E ι) m C).comp he
  rw [add_zero] at hg
  change MeasurePreserving (realize m U v) (GaussianNorm.law (coordMean v (mat Uᵀ m))) (multivariateGaussian m C)
  have heq : realize m U v = (fun x : E ι => m+x) ∘ (mat K) ∘ (fun x : ι → ℝ => WithLp.toLp 2 (fun i => x i-coordMean v (mat Uᵀ m) i)) := rfl
  rw [heq]
  exact hg

private theorem realize_norm {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (m : E ι) (x : ι → ℝ) :
    let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
    let v := hC.isHermitian.eigenvalues
    ‖realize m U v x‖^2 = nullMass v (mat Uᵀ m) + Spectral.squared v x := by
  let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
  let v := hC.isHermitian.eigenvalues
  let z := mat Uᵀ m
  let y := WithLp.toLp 2 (fun i => x i-coordMean v z i)
  have hU : mat U z = m := by rw [show mat U z=mat (U*Uᵀ) m from (mat_mul ..).symm,unitary_right hC,mat_one]
  change ‖m+mat (U*diagonal (fun i => √(v i))) y‖^2=nullMass v z+Spectral.squared v x
  rw [mat_mul,← hU,← map_add,unitary_norm U (unitary_left hC),EuclideanSpace.real_norm_sq_eq,
    nullMass,Spectral.squared,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (z i+mat (diagonal (fun i => √(v i))) y i)^2=_
  rw [diag_action]
  exact (local_identities (z := z i) (y := x i) (hC.eigenvalues_nonneg i)).1

/-- Two physical-coordinate tail inequalities, with the exact variance
term and the Euclidean operator norm. Strict inequalities include C=0. -/
theorem tails {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (m : E ι) {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian m C).real
      {y | C.trace+‖m‖^2+2*√(variance C m*x)+2*‖mat C‖*x < ‖y‖^2} ≤ exp (-x) ∧
    (multivariateGaussian m C).real
      {y | ‖y‖^2 < C.trace+‖m‖^2-2*√(variance C m*x)} ≤ exp (-x) := by
  let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
  let v := hC.isHermitian.eigenvalues
  let z := mat Uᵀ m
  let β := coordMean v z
  have hz : ‖z‖=‖m‖ := unitary_norm Uᵀ (by rw [transpose_transpose]; exact unitary_right hC) m
  have ht := mean_identity v z hC.eigenvalues_nonneg
  have ht' : nullMass v z + TraceTails.mean v β = C.trace+‖m‖^2 := by
    rw [ht,hz,hC.isHermitian.trace_eq_sum_eigenvalues]
    rfl
  have hv : TraceTails.varianceTerm v β=variance C m := by
    rw [variance_identity v z hC.eigenvalues_nonneg,variance,spectral_trace_sq hC,spectral_quad hC m]
  have hlaw : MeasurePreserving (realize m U v) (GaussianNorm.law β) (multivariateGaussian m C) := realize_law hC m
  have hp (y : ι → ℝ) : ‖realize m U v y‖^2 = nullMass v z+Spectral.squared v y := realize_norm hC m y
  have h₁ := TraceTails.upper_tail v β hC.eigenvalues_nonneg (eigenvalue_le_norm hC) (norm_nonneg _) hx
  have h₂ := TraceTails.lower_tail v β hC.eigenvalues_nonneg hx
  constructor
  · rw [← hlaw.map_eq,map_measureReal_apply hlaw.measurable (measurableSet_lt measurable_const
      (show Measurable (fun y : E ι => ‖y‖^2) by fun_prop))]
    refine (measureReal_mono ?_).trans h₁
    intro y hy
    change C.trace+‖m‖^2+2*√(variance C m*x)+2*‖mat C‖*x < ‖realize m U v y‖^2 at hy
    change TraceTails.mean v β+2*√(TraceTails.varianceTerm v β*x)+2*‖mat C‖*x < Spectral.squared v y
    rw [hv]
    rw [hp,← ht'] at hy
    linarith
  · rw [← hlaw.map_eq,map_measureReal_apply hlaw.measurable (measurableSet_lt
      (show Measurable (fun y : E ι => ‖y‖^2) by fun_prop) measurable_const)]
    refine (measureReal_mono ?_).trans h₂
    intro y hy
    change ‖realize m U v y‖^2 < C.trace+‖m‖^2-2*√(variance C m*x) at hy
    change Spectral.squared v y < TraceTails.mean v β-2*√(TraceTails.varianceTerm v β*x)
    rw [hv]
    rw [hp,← ht'] at hy
    linarith

/-- The noncentral term admits a bound uniform in the direction of the shift. -/
theorem variance_bound (C : Matrix ι ι ℝ) (m : E ι) :
    variance C m ≤ (C*C).trace+2*‖mat C‖*‖m‖^2 := by
  have he := (real_inner_le_norm m (mat C m)).trans
    (mul_le_mul_of_nonneg_left ((mat C).le_opNorm m) (norm_nonneg m))
  unfold variance
  linarith

theorem trace_square_bound {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    (C*C).trace ≤ ‖mat C‖*C.trace := by
  rw [spectral_trace_sq hC,hC.isHermitian.trace_eq_sum_eigenvalues,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by
    change (hC.isHermitian.eigenvalues i)^2 ≤ ‖mat C‖*hC.isHermitian.eigenvalues i
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (eigenvalue_le_norm hC i) (hC.eigenvalues_nonneg i))

theorem variance_trace_bound {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (m : E ι) :
    variance C m ≤ ‖mat C‖*(C.trace+2*‖m‖^2) := by
  linarith only [variance_bound C m,trace_square_bound hC]

theorem tails_of_variance_le {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (m : E ι) {x V : ℝ}
    (hx : 0 < x) (hV : variance C m ≤ V) :
    (multivariateGaussian m C).real
      {y | C.trace+‖m‖^2+2*√(V*x)+2*‖mat C‖*x < ‖y‖^2} ≤ exp (-x) ∧
    (multivariateGaussian m C).real
      {y | ‖y‖^2 < C.trace+‖m‖^2-2*√(V*x)} ≤ exp (-x) := by
  obtain ⟨hu,hl⟩ := tails hC m hx
  have hh := sqrt_le_sqrt (mul_le_mul_of_nonneg_right hV hx.le)
  constructor
  · apply (measureReal_mono ?_).trans hu
    intro y hy
    exact (by linarith only [hh] : C.trace+‖m‖^2+2*√(variance C m*x)+2*‖mat C‖*x ≤ _).trans_lt hy
  · apply (measureReal_mono ?_).trans hl
    intro y hy
    exact (show ‖y‖^2 < _ from hy).trans_le (by linarith only [hh])

theorem tails_op {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (m : E ι) {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian m C).real
      {y | C.trace+‖m‖^2+2*√(((C*C).trace+2*‖mat C‖*‖m‖^2)*x)+2*‖mat C‖*x < ‖y‖^2} ≤ exp (-x) ∧
    (multivariateGaussian m C).real
      {y | ‖y‖^2 < C.trace+‖m‖^2-2*√(((C*C).trace+2*‖mat C‖*‖m‖^2)*x)} ≤ exp (-x) :=
  tails_of_variance_le hC m hx (variance_bound C m)

/-- Direction-free upper and lower bounds suitable for a confidence ball
that does not know the mean or the eigenvectors in which it falls. -/
theorem tails_trace {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (m : E ι) {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian m C).real
      {y | C.trace+‖m‖^2+2*√(‖mat C‖*(C.trace+2*‖m‖^2)*x)+2*‖mat C‖*x < ‖y‖^2} ≤ exp (-x) ∧
    (multivariateGaussian m C).real
      {y | ‖y‖^2 < C.trace+‖m‖^2-2*√(‖mat C‖*(C.trace+2*‖m‖^2)*x)} ≤ exp (-x) :=
  tails_of_variance_le hC m hx (variance_trace_bound hC m)

/-- Explicit pushforward to independent noncentral coordinates, including
the part of the mean in the covariance kernel. -/
theorem normSq_law_explicit {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (m : E ι) :
    let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
    let v := hC.isHermitian.eigenvalues
    let z := mat Uᵀ m
    (multivariateGaussian m C).map (fun y => ‖y‖^2) =
      (GaussianNorm.law (fun i => z i/√(v i))).map
        (fun y => (∑ i, if v i=0 then (z i)^2 else 0)+Spectral.squared v y) := by
  let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
  let v := hC.isHermitian.eigenvalues
  let z := mat Uᵀ m
  have h : MeasurePreserving (realize m U v) (GaussianNorm.law (coordMean v z)) (multivariateGaussian m C) := realize_law hC m
  rw [← h.map_eq,Measure.map_map (by fun_prop) h.measurable]
  congr 1
  funext y
  exact realize_norm hC m y

/-- The squared norm is a weighted noncentral chi-square plus the
deterministic squared component of the mean in the covariance kernel. -/
theorem normSq_law {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (m : E ι) :
    let v := hC.isHermitian.eigenvalues
    ∃ (β : ι → ℝ) (b : ℝ), 0≤b ∧
      (multivariateGaussian m C).map (fun y => ‖y‖^2) = (GaussianNorm.law β).map (fun y => b+Spectral.squared v y) := by
  let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
  let v := hC.isHermitian.eigenvalues
  let z := mat Uᵀ m
  have hN : 0≤nullMass v z := by unfold nullMass; exact Finset.sum_nonneg fun i _ => by split <;> positivity
  exact ⟨coordMean v z,nullMass v z,hN,normSq_law_explicit hC m⟩

theorem centered_normSq_law {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    (multivariateGaussian 0 C).map (fun y => ‖y‖^2) =
      (GaussianNorm.law (0 : ι → ℝ)).map (Spectral.squared hC.isHermitian.eigenvalues) := by
  let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
  let v := hC.isHermitian.eigenvalues
  have hb : coordMean v (mat Uᵀ (0 : E ι)) = 0 := by ext i; simp [coordMean]
  have h0 : nullMass v (mat Uᵀ (0 : E ι))=0 := by simp [nullMass]
  have hl := realize_law hC (0:E ι)
  change MeasurePreserving (realize 0 U v) (GaussianNorm.law (coordMean v (mat Uᵀ (0 : E ι)))) (multivariateGaussian 0 C) at hl
  rw [hb] at hl
  rw [← hl.map_eq,Measure.map_map (by fun_prop) hl.measurable]
  congr 1
  funext y
  change ‖realize 0 U v y‖^2 = _
  rw [show ‖realize 0 U v y‖^2=nullMass v (mat Uᵀ (0 : E ι))+Spectral.squared v y from realize_norm hC 0 y,h0,zero_add]

/-- The noncentral coordinates and the contribution from zero eigenvalues
in the original covariance eigenbasis. -/
theorem spectral_tail_explicit {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (m : E ι) (r : ℝ) :
    let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
    let v := hC.isHermitian.eigenvalues
    let z := mat Uᵀ m
    (multivariateGaussian m C).real {y | r < ‖y‖^2} =
      (GaussianNorm.law (fun i => z i/√(v i))).real
        {y | r < (∑ i, if v i=0 then (z i)^2 else 0)+Spectral.squared v y} := by
  let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
  let v := hC.isHermitian.eigenvalues
  let z := mat Uᵀ m
  have h : MeasurePreserving (realize m U v) (GaussianNorm.law (coordMean v z)) (multivariateGaussian m C) := realize_law hC m
  rw [← h.map_eq,map_measureReal_apply h.measurable (measurableSet_lt measurable_const
    (show Measurable (fun y : E ι => ‖y‖^2) by fun_prop))]
  congr 1
  ext y
  change r<‖realize m U v y‖^2 ↔ r<nullMass v z+Spectral.squared v y
  rw [show ‖realize m U v y‖^2=nullMass v z+Spectral.squared v y from realize_norm hC m y]

/-- For every threshold simultaneously, the true Gaussian upper tail is
the diagonal quadratic upper tail with a deterministic null-space offset. -/
theorem spectral_tail {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (m : E ι) :
    ∃ (β : ι → ℝ) (b : ℝ), 0≤b ∧ ∀ r : ℝ,
      (multivariateGaussian m C).real {y | r < ‖y‖^2} =
        (GaussianNorm.law β).real {y | r < b+Spectral.squared hC.isHermitian.eigenvalues y} := by
  obtain ⟨β,b,hb,h⟩ := normSq_law hC m
  refine ⟨β,b,hb,fun r => ?_⟩
  have he := congrArg (fun Q : Measure ℝ => Q.real (Ioi r)) h
  change ((multivariateGaussian m C).map (fun y => ‖y‖^2)).real (Ioi r) =
    ((GaussianNorm.law β).map (fun y => b+Spectral.squared hC.isHermitian.eigenvalues y)).real (Ioi r) at he
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    map_measureReal_apply (by unfold Spectral.squared; fun_prop) measurableSet_Ioi] at he
  exact he

end
end ConfidenceBalls.TraceGaussian
