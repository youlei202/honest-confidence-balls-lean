module

public import ConfidenceBalls.TraceQuantileMatrix

/-! Scale of the centered Gaussian benchmark and the calibrated tilt.
The estimates apply uniformly over nonzero positive semidefinite matrices. -/

@[expose] public section

namespace ConfidenceBalls.TraceQuantile

open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped ENNReal NNReal Topology Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem center_matrixBound {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (L : ℝ) :
    matrixBound 0 hC L = bound hC.isHermitian.eigenvalues 0 0 L := by
  have hm : scaledMean (0 : Vec ι) hC=0 := by funext i; simp [scaledMean,eigenMean]
  simp [matrixBound,hm,kernelMass,eigenMean]

theorem opNorm_le_of_eigenvalues {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, hC.isHermitian.eigenvalues i ≤ c) : ‖TraceGaussian.mat C‖ ≤ c := by
  let U : Matrix ι ι ℝ := hC.isHermitian.eigenvectorUnitary
  let a := hC.isHermitian.eigenvalues
  have hu : Uᵀ*U=1 := TraceGaussian.unitary_left hC
  have hu' : Uᵀᵀ*Uᵀ=1 := by rw [transpose_transpose]; exact TraceGaussian.unitary_right hC
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  let y := TraceGaussian.mat Uᵀ x
  have hy : ‖y‖=‖x‖ := TraceGaussian.unitary_norm Uᵀ hu' x
  have he : C=U*diagonal a*Uᵀ := TraceGaussian.spectral_factor hC
  rw [he,TraceGaussian.mat_mul,TraceGaussian.mat_mul,TraceGaussian.unitary_norm U hu,← hy]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [TraceGaussian.diag_action,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hC.eigenvalues_nonneg i) (h i) 2) (sq_nonneg _)

theorem positive_trace {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (h₀ : C≠0) : 0<C.trace := by
  rw [hC.isHermitian.trace_eq_sum_eigenvalues]
  obtain ⟨j,hj⟩ := eigenvalue_pos hC h₀
  exact hj.trans_le (Finset.single_le_sum (fun i _ => hC.eigenvalues_nonneg i) (Finset.mem_univ _))

theorem positive_opNorm {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (h₀ : C≠0) :
    0 < ‖TraceGaussian.mat C‖ := by
  obtain ⟨j,hj⟩ := eigenvalue_pos hC h₀
  exact hj.trans_le (TraceGaussian.eigenvalue_le_norm hC j)

omit [DecidableEq ι] in
private theorem moderate_logMoment (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {M : ℝ}
    (hM : 0<M) (hA : ∀ i, a i≤M) :
    let k := 1/(4*M)
    Spectral.logMoment a 0 k ≤ 2*k*(∑ i, a i) := by
  let k := 1/(4*M)
  have hk : 0<k := by dsimp [k];positivity
  have hKM : k*M=1/4 := by dsimp [k];field_simp
  change _ ≤ 2*k*(∑ i, a i)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hx : 0≤2*k*a i := by positivity [ha i]
  have hx' : 2*k*a i ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_left (hA i) hk.le]
  let d := 1-2*k*a i
  have hd : 0<d := by dsimp [d];linarith
  have hlog := log_le_sub_one_of_pos (inv_pos.mpr hd)
  rw [log_inv] at hlog
  have hfrac : d⁻¹-1=(2*k*a i)/d := by field_simp [hd.ne'];dsimp [d];ring
  have hsmall : (2*k*a i)/d ≤ 4*k*a i := by
    apply (div_le_iff₀ hd).mpr
    have H := mul_le_mul_of_nonneg_left (show 1/2≤d by dsimp [d];linarith) (show 0≤4*k*a i by positivity [ha i])
    linarith
  change -log d/2+(1/d-1)*(0:ι→ℝ) i^2/2 ≤ _
  simp only [Pi.zero_apply,zero_pow (by decide : 2≠0),mul_zero,zero_div,add_zero]
  linarith

/-- The actual entropy-calibrated optimizing tilt satisfies all four
estimates used in the bounded-trace branch of the proportional-gain proof. -/
theorem center_calibration {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (h₀ : C≠0) {L : ℝ} (hL : 0<L) :
    let a := hC.isHermitian.eigenvalues
    let x := matrixBound 0 hC L
    ∃ h, admissible a h ∧ energy a 0 h = L ∧ center a 0 h=x ∧ L ≤ h*x ∧
      C.trace ≤ x ∧ 2*L*‖TraceGaussian.mat C‖ ≤ x ∧ x ≤ 4*L*‖TraceGaussian.mat C‖+2*C.trace := by
  let M := ‖TraceGaussian.mat C‖
  let a := hC.isHermitian.eigenvalues
  let x := matrixBound 0 hC L
  have hM : 0<M := positive_opNorm hC h₀
  have hA (i : ι) : a i ≤ M := TraceGaussian.eigenvalue_le_norm hC i
  obtain ⟨h,hh,he⟩ := exists_tilt a 0 hC.eigenvalues_nonneg (eigenvalue_pos hC h₀) hL
  have hstat : x=center a 0 h := by
    rw [show x=bound a 0 0 L from center_matrixBound hC L,bound_eq_center a 0 0 hh he,zero_add]
  have hid := tilt_identity a 0 hh.2
  rw [he,← hstat] at hid
  have hx : L ≤ h*x := by linarith [logMoment_nonneg (m := (0:ι→ℝ)) hC.eigenvalues_nonneg hh]
  have htr : C.trace = ∑ i, a i := hC.isHermitian.trace_eq_sum_eigenvalues
  have htr' : C.trace ≤ x := by
    rw [htr,hstat]
    unfold center
    apply Finset.sum_le_sum
    intro i _
    simp only [Pi.zero_apply,zero_pow (by decide : 2≠0),Radial.radiusAt,one_mul,zero_mul,add_zero]
    exact le_mul_of_one_le_right (hC.eigenvalues_nonneg i) (factor_ge_one hC.eigenvalues_nonneg hh.1.le hh.2 i)
  have hxh : 0 < x := (positive_trace hC h₀).trans_le htr'
  have hop : M ≤ x/(2*L) := by
    apply opNorm_le_of_eigenvalues hC (by positivity)
    intro i
    apply (le_div_iff₀ (by positivity)).mpr
    have hl := mul_le_mul_of_nonneg_right hx (show 0≤2*a i by positivity [hC.eigenvalues_nonneg i])
    have hd := mul_le_mul_of_nonneg_right (show 2*h*a i≤1 by linarith [hh.2 i]) hxh.le
    linarith
  let k := 1/(4*M)
  have hk : 0<k := by dsimp [k];positivity
  have hkM : k*M=1/4 := by dsimp [k];field_simp
  have hkd (i : ι) : 0<1-2*k*a i := by nlinarith [mul_le_mul_of_nonneg_left (hA i) hk.le]
  have hs := supporting_bound a 0 hh.2 hkd
  rw [he,← hstat] at hs
  have hlog := moderate_logMoment a hC.eigenvalues_nonneg hM hA
  change Spectral.logMoment a 0 k ≤ 2*k*(∑ i, a i) at hlog
  have hu : k*x ≤ k*(4*L*M+2*C.trace) := by
    rw [htr]
    nlinarith [show k*(4*L*M)=L by rw [show k*(4*L*M)=4*L*(k*M) by ring,hkM]; ring]
  exact ⟨h,hh,he,hstat.symm,hx,htr',by nlinarith [(le_div_iff₀ (by positivity)).mp hop],
    le_of_mul_le_mul_left hu hk⟩

/-- The squared quantile is uniformly of the order of trace plus largest
eigenvalue times confidence exponent. -/
theorem centered_benchmark :
    ∃ L₀>0, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
      (_hC : C.PosSemidef), C≠0 → ∀ {L : ℝ}, L₀≤L →
      (C.trace+L*‖TraceGaussian.mat C‖)/4 ≤ (normQuantile 0 C L)^2 ∧
      (normQuantile 0 C L)^2 ≤ 4*L*‖TraceGaussian.mat C‖+2*C.trace := by
  obtain ⟨K,hK,H⟩ := uniform_matrix_sandwich (ε := 1/2) (by norm_num) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro I _ _ C hC hn L hL
  have hL0 := hK.trans_le hL
  obtain ⟨h,hh,he,hc,hx,ht,hl,hu⟩ := center_calibration hC hn hL0
  have H' := H (0 : Vec I) hC hn hL
  rw [normQuantile_eq_sqrt _ hC hn hL0,sq_sqrt (squareQuantile_nonneg _ hC hn hL0)]
  constructor <;> linarith [H'.1,H'.2,show 0≤L*‖TraceGaussian.mat C‖ by positivity]

private theorem centered_cap {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {L : ℝ} (hL : 0<L) :
    squareQuantile 0 C L ≤ C.trace+2*√(‖TraceGaussian.mat C‖*C.trace*L)+2*‖TraceGaussian.mat C‖*L := by
  have hu := (TraceGaussian.tails_trace hC (0:Vec ι) hL).1
  simp at hu
  unfold squareQuantile
  apply csInf_le
  · exact ⟨0,fun _ h => h.1⟩
  · exact ⟨by positivity [hC.trace_nonneg],by simpa [mul_assoc] using hu⟩

/-- In high effective dimension the squared quantile is asymptotic to the
trace even when every covariance matrix has a different eigenbasis. -/
theorem high_effective_dimension (I : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    (C : (n : ℕ) → Matrix (I n) (I n) ℝ) (hC : ∀ n, (C n).PosSemidef) (hn : ∀ n, C n ≠ 0)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (heff : Tendsto (fun n => ‖TraceGaussian.mat (C n)‖*L n/(C n).trace) atTop (𝓝 0)) :
    Tendsto (fun n => (normQuantile 0 (C n) (L n))^2/(C n).trace) atTop (𝓝 1) := by
  let z (n : ℕ) := ‖TraceGaussian.mat (C n)‖*L n/(C n).trace
  have hz : Tendsto z atTop (𝓝 0) := heff
  have hup : Tendsto (fun n => 1+2*√(z n)+2*z n) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      (((continuous_sqrt.tendsto 0).comp hz).const_mul 2)).add (hz.const_mul 2)
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨r,hr,hr'⟩ := exists_between (show max l 0 < 1 from max_lt hl zero_lt_one)
    let e := 1-r
    obtain ⟨K,hK,H⟩ := uniform_matrix_sandwich (ε := e) (by dsimp [e];linarith)
      (by dsimp [e];linarith [(le_max_right l 0).trans_lt hr])
    filter_upwards [hL.eventually_ge_atTop K] with n hn'
    have hL0 := hK.trans_le hn'
    obtain ⟨_,_,_,_,_,htr,_,_⟩ := center_calibration (hC n) (hn n) hL0
    have hq := (H (0 : Vec (I n)) (hC n) (hn n) hn').1
    have htr' := positive_trace (hC n) (hn n)
    rw [normQuantile_eq_sqrt _ (hC n) (hn n) hL0,sq_sqrt (squareQuantile_nonneg _ (hC n) (hn n) hL0)]
    apply (lt_div_iff₀ htr').mpr
    exact (mul_lt_mul_of_pos_right ((le_max_left l 0).trans_lt hr) htr').trans_le
      ((mul_le_mul_of_nonneg_left htr (le_max_right l 0 |>.trans hr.le)).trans
        (by simpa [e] using hq))
  · intro r hr
    filter_upwards [hL.eventually_gt_atTop 0,hup.eventually_lt_const hr] with n hLn hnear
    have htr := positive_trace (hC n) (hn n)
    apply lt_of_le_of_lt _ hnear
    rw [normQuantile_eq_sqrt _ (hC n) (hn n) hLn,sq_sqrt (squareQuantile_nonneg _ (hC n) (hn n) hLn)]
    apply (div_le_iff₀ htr).mpr
    apply (centered_cap (hC n) hLn).trans
    have hsq : √(‖TraceGaussian.mat (C n)‖*(C n).trace*L n)=√(z n)*(C n).trace := by
      have he : ‖TraceGaussian.mat (C n)‖*(C n).trace*L n=z n*((C n).trace)^2 := by
        dsimp [z];field_simp
      rw [he,sqrt_mul (show 0≤z n by dsimp [z];positivity),sqrt_sq htr.le]
    have hzn : z n*(C n).trace=‖TraceGaussian.mat (C n)‖*L n := div_mul_cancel₀ _ htr.ne'
    rw [hsq]
    nlinarith

end
end ConfidenceBalls.TraceQuantile
