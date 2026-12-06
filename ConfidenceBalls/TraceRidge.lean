module

public import ConfidenceBalls.TraceGaussianModel

/-! Spectral coordinates for the Gaussian ridge prior with an arbitrary
rectangular regression matrix. All formulas include rank-zero designs. -/

@[expose] public section

namespace ConfidenceBalls.TraceRidge

open Matrix Real TraceGaussian
open scoped Matrix RealInnerProductSpace

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def gram (K : Matrix κ ι ℝ) : Matrix ι ι ℝ := Kᵀ*K

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem gram_psd (K : Matrix κ ι ℝ) : (gram K).PosSemidef := by
  simpa only [gram,conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self K

def basis (K : Matrix κ ι ℝ) : Matrix ι ι ℝ := (gram_psd K).isHermitian.eigenvectorUnitary

def spectrum (K : Matrix κ ι ℝ) : ι → ℝ := (gram_psd K).isHermitian.eigenvalues

def design (K : Matrix κ ι ℝ) : Matrix κ ι ℝ := K*basis K

def variance (K : Matrix κ ι ℝ) (t : ℝ) (i : ι) : ℝ := 1+t*spectrum K i

def residual (K : Matrix κ ι ℝ) (t : ℝ) : Matrix κ κ ℝ :=
  design K*diagonal (fun i => (variance K t i)⁻¹)*(design K)ᵀ

def gain (K : Matrix κ ι ℝ) (t : ℝ) : Matrix κ κ ℝ :=
  design K*diagonal (fun i => 1-(variance K t i)⁻¹)*(design K)ᵀ

omit [DecidableEq κ] in
theorem basis_left (K : Matrix κ ι ℝ) : (basis K)ᵀ*basis K=1 := unitary_left (gram_psd K)

omit [DecidableEq κ] in
theorem basis_right (K : Matrix κ ι ℝ) : basis K*(basis K)ᵀ=1 := unitary_right (gram_psd K)

omit [DecidableEq κ] in
theorem spectrum_nonneg (K : Matrix κ ι ℝ) (i : ι) : 0 ≤ spectrum K i := (gram_psd K).eigenvalues_nonneg i

omit [DecidableEq κ] in
theorem one_le_variance (K : Matrix κ ι ℝ) {t : ℝ} (ht : 0≤t) (i : ι) : 1 ≤ variance K t i :=
  le_add_of_nonneg_right (mul_nonneg ht (spectrum_nonneg K i))

omit [DecidableEq κ] in
theorem design_gram (K : Matrix κ ι ℝ) : (design K)ᵀ*design K=diagonal (spectrum K) := by
  have he : gram K=basis K*diagonal (spectrum K)*(basis K)ᵀ := spectral_factor (gram_psd K)
  rw [design,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Kᵀ]
  change (basis K)ᵀ*(gram K*basis K)=_
  rw [he,Matrix.mul_assoc _ (basis K)ᵀ,basis_left,Matrix.mul_one,← Matrix.mul_assoc,basis_left,Matrix.one_mul]

omit [DecidableEq κ] in
theorem design_cov (K : Matrix κ ι ℝ) : design K*(design K)ᵀ=K*Kᵀ := by
  rw [design,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (basis K),basis_right,Matrix.one_mul]

omit [DecidableEq κ] in
theorem cov_split (K : Matrix κ ι ℝ) (t : ℝ) : K*Kᵀ=gain K t+residual K t := by
  rw [gain,residual,← Matrix.add_mul,← Matrix.mul_add,diagonal_add]
  have hid : (fun i => (1-(variance K t i)⁻¹)+(variance K t i)⁻¹) = fun _ => 1 := by
    funext i
    simp
  rw [hid,diagonal_one,Matrix.mul_one,design_cov]

omit [DecidableEq κ] in
theorem residual_psd (K : Matrix κ ι ℝ) {t : ℝ} (ht : 0<t) : (residual K t).PosSemidef :=
  cov_image _ (Matrix.PosSemidef.diagonal fun i => inv_nonneg.mpr (zero_le_one.trans (one_le_variance K ht.le i)))

omit [DecidableEq κ] in
theorem gain_psd (K : Matrix κ ι ℝ) {t : ℝ} (ht : 0<t) : (gain K t).PosSemidef :=
  cov_image _ (Matrix.PosSemidef.diagonal fun i => sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_variance K ht.le i)))

omit [DecidableEq κ] in
theorem residual_trace_le (K : Matrix κ ι ℝ) {t : ℝ} (ht : 0<t) :
    (residual K t).trace ≤ (K*Kᵀ).trace := by
  rw [cov_split K t,Matrix.trace_add]
  exact le_add_of_nonneg_left (gain_psd K ht).trace_nonneg

omit [DecidableEq κ] in
theorem sum_excess (K : Matrix κ ι ℝ) (t : ℝ) :
    ∑ i, (variance K t i-1) = t*(K*Kᵀ).trace := by
  have he : (K*Kᵀ).trace = ∑ i, spectrum K i := by
    rw [Matrix.trace_mul_comm]
    exact (gram_psd K).isHermitian.trace_eq_sum_eigenvalues
  rw [he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by dsimp [variance]; ring

private theorem gram_norm (J : Matrix κ ι ℝ) : ‖mat (J*Jᵀ)‖=‖mat (Jᵀ*J)‖ := by
  have hadj : (mat J).adjoint=mat Jᵀ := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right,inner_mat]
  have hleft : mat (J*Jᵀ)=(mat J).comp (mat Jᵀ) := by
    apply ContinuousLinearMap.ext
    exact mat_mul J Jᵀ
  have hright : mat (Jᵀ*J)=(mat Jᵀ).comp (mat J) := by
    apply ContinuousLinearMap.ext
    exact mat_mul Jᵀ J
  rw [hleft,hright,← hadj,ContinuousLinearMap.norm_adjoint_comp_self]
  simpa only [ContinuousLinearMap.adjoint_adjoint,LinearIsometryEquiv.norm_map] using
    ContinuousLinearMap.norm_adjoint_comp_self (mat J).adjoint

private theorem diagonal_bound (a : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) (ha : ∀ i, 0≤a i) (hac : ∀ i, a i≤c) :
    ‖mat (diagonal a)‖≤c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [diag_action,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha i) (hac i) 2) (sq_nonneg _)

theorem residual_op_le (K : Matrix κ ι ℝ) {t : ℝ} (ht : 0<t) : ‖mat (residual K t)‖≤1/t := by
  let v := variance K t
  let w i := √((v i)⁻¹)
  let W := diagonal w
  let J := design K*W
  have hv i : 0<v i := zero_lt_one.trans_le (one_le_variance K ht.le i)
  have hw i : w i*w i=(v i)⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr (hv i).le)
  have hWT : Wᵀ=W := diagonal_transpose _
  have hJJ : J*Jᵀ=residual K t := by
    have hh : W*W=diagonal (fun i => (v i)⁻¹) := by
      rw [show W=diagonal w from rfl,diagonal_mul_diagonal]
      exact congrArg diagonal (funext hw)
    change (design K*W)*(design K*W)ᵀ=_
    rw [transpose_mul,hWT,Matrix.mul_assoc,← Matrix.mul_assoc W,hh,← Matrix.mul_assoc]
    rfl
  have hJ' : Jᵀ*J=diagonal (fun i => spectrum K i/v i) := by
    change (design K*W)ᵀ*(design K*W)=_
    rw [transpose_mul,hWT,Matrix.mul_assoc,← Matrix.mul_assoc (design K)ᵀ,design_gram]
    change diagonal w*(diagonal (spectrum K)*diagonal w)=_
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    change w i*(spectrum K i*w i)=spectrum K i/v i
    rw [div_eq_mul_inv,← hw]
    ring
  rw [← hJJ,gram_norm,hJ']
  apply diagonal_bound _ (by positivity) (fun i => div_nonneg (spectrum_nonneg K i) (hv i).le)
  intro i
  rw [div_le_div_iff₀ (hv i) ht]
  dsimp [v,variance]
  linarith

/-- The extra inverse-exponent term keeps the prior scale positive when
the regression matrix vanishes on an arbitrary subset of indices. -/
def ridgeTime (L Q r : ℝ) : ℝ := L/(Q*(√r+1/L))

/-- The same prior gives a small diagnostic likelihood cost and a
negligible residual covariance measured in the benchmark units. -/
theorem ridge_controls (K : Matrix κ ι ℝ) {L Q : ℝ} (hL : 0<L) (hQ : 0<Q) :
    let r := (K*Kᵀ).trace/Q
    let t := ridgeTime L Q r
    0<t ∧ 0≤r ∧ 0 ≤ (∑ i, (variance K t i-1))/L ∧
    (∑ i, (variance K t i-1))/L ≤ √r ∧
    ((residual K t).trace+L*‖mat (residual K t)‖)/Q ≤ r+√r+1/L := by
  let S := (K*Kᵀ).trace
  have hS : 0 ≤ S := by
    have H := (gram_psd K).trace_nonneg
    change 0 ≤ (Kᵀ*K).trace at H
    simpa only [S,Matrix.trace_mul_comm K Kᵀ] using H
  let r := S/Q
  let t := ridgeTime L Q r
  let c := √r+1/L
  have hr : 0≤r := div_nonneg hS hQ.le
  have hc : 0<c := add_pos_of_nonneg_of_pos (sqrt_nonneg _) (by positivity)
  have ht : 0<t := div_pos hL (mul_pos hQ hc)
  have hQr : r*Q=S := div_mul_cancel₀ _ hQ.ne'
  have ht' : t*(Q*c)=L := div_mul_cancel₀ _ (mul_pos hQ hc).ne'
  have htpos := (mul_pos hQ hc).ne'
  have hratio : (t*S)/L = r/c := by
    change (L/(Q*c)*S)/L=_
    field_simp [hc.ne',hQ.ne',hL.ne']
    linarith
  have hcR : r ≤ √r*c := by
    dsimp [c]
    rw [mul_add,mul_self_sqrt hr]
    exact le_add_of_nonneg_right (by positivity)
  have hLoss : L*(1/t)=Q*c := by
    rw [mul_one_div,div_eq_iff ht.ne']
    linarith
  change 0<t ∧ 0≤r ∧ 0≤(∑ i, (variance K t i-1))/L ∧
    (∑ i, (variance K t i-1))/L ≤ √r ∧
    ((residual K t).trace+L*‖mat (residual K t)‖)/Q ≤ r+√r+1/L
  rw [sum_excess,show (K*Kᵀ).trace=S from rfl,hratio]
  refine ⟨ht,hr,div_nonneg hr hc.le,(div_le_iff₀ hc).mpr hcR,?_⟩
  have htr := residual_trace_le K ht
  change (residual K t).trace ≤ S at htr
  have ho := mul_le_mul_of_nonneg_left (residual_op_le K ht) hL.le
  rw [hLoss] at ho
  rw [div_le_iff₀ hQ]
  change (residual K t).trace+L*‖mat (residual K t)‖ ≤ (r+√r+1/L)*Q
  rw [show r+√r+1/L = r+c by dsimp [c]; ring]
  nlinarith only [htr,ho,hQr]

end
end ConfidenceBalls.TraceRidge
