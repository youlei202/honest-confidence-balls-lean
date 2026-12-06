module

public import ConfidenceBalls.TraceQuantileStability
public import ConfidenceBalls.TraceGaussian

/-! Spectral quantile bounds in the physical Euclidean coordinates of a
possibly singular covariance matrix. The squared and unsquared quantiles
are defined directly from the actual multivariate Gaussian law. -/

@[expose] public section

namespace ConfidenceBalls.TraceQuantile

open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped ENNReal NNReal Topology Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Vec (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

def squareQuantile (m : Vec ι) (C : Matrix ι ι ℝ) (L : ℝ) :=
  sInf {r : ℝ | 0 ≤ r ∧ (multivariateGaussian m C).real {y | r < ‖y‖^2} ≤ exp (-L)}

def normQuantile (m : Vec ι) (C : Matrix ι ι ℝ) (L : ℝ) :=
  sInf {r : ℝ | 0 ≤ r ∧ (multivariateGaussian m C).real {y | r < ‖y‖} ≤ exp (-L)}

def eigenMean (m : Vec ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) : Vec ι :=
  TraceGaussian.mat (↑hC.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ m

def scaledMean (m : Vec ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (i : ι) :=
  eigenMean m hC i / √(hC.isHermitian.eigenvalues i)

def kernelMass (m : Vec ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :=
  ∑ i, if hC.isHermitian.eigenvalues i = 0 then (eigenMean m hC i)^2 else 0

def matrixBound (m : Vec ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (L : ℝ) :=
  bound hC.isHermitian.eigenvalues (scaledMean m hC) (kernelMass m hC) L

theorem kernelMass_nonneg (m : Vec ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    0 ≤ kernelMass m hC := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> positivity

theorem eigenvalue_pos {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (h₀ : C≠0) :
    ∃ i, 0 < hC.isHermitian.eigenvalues i := by
  by_contra! h
  apply h₀
  apply hC.isHermitian.eigenvalues_eq_zero_iff.mp
  funext i
  exact le_antisymm (h i) (hC.eigenvalues_nonneg i)

theorem matrix_spectral_tail (m : Vec ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (r : ℝ) :
    (multivariateGaussian m C).real {y | r < ‖y‖^2} =
      (GaussianNorm.law (scaledMean m hC)).real
        {x | r < kernelMass m hC + Spectral.squared hC.isHermitian.eigenvalues x} :=
  TraceGaussian.spectral_tail_explicit hC m r

theorem squareQuantile_spectral (m : Vec ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (L : ℝ) :
    squareQuantile m C L = quantile hC.isHermitian.eigenvalues (scaledMean m hC) (kernelMass m hC) L := by
  simp only [squareQuantile,quantile,matrix_spectral_tail m hC]

theorem squareQuantile_tail (m : Vec ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (h₀ : C≠0)
    {L : ℝ} (hL : 0 < L) :
    (multivariateGaussian m C).real {y | squareQuantile m C L < ‖y‖^2} ≤ exp (-L) := by
  rw [matrix_spectral_tail m hC,squareQuantile_spectral m hC]
  exact quantile_tail _ _ hC.eigenvalues_nonneg (eigenvalue_pos hC h₀) (kernelMass_nonneg m hC) hL

theorem squareQuantile_nonneg (m : Vec ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (h₀ : C≠0)
    {L : ℝ} (hL : 0 < L) : 0 ≤ squareQuantile m C L := by
  rw [squareQuantile_spectral m hC,quantile]
  apply le_csInf
  · exact ⟨matrixBound m hC L,(bound_pos _ _ hC.eigenvalues_nonneg (eigenvalue_pos hC h₀)
      (kernelMass_nonneg m hC) hL).le,bound_tail _ _ hC.eigenvalues_nonneg (eigenvalue_pos hC h₀) _ hL⟩
  · intro r hr
    exact hr.1

theorem normQuantile_eq_sqrt (m : Vec ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (h₀ : C≠0)
    {L : ℝ} (hL : 0 < L) : normQuantile m C L = √(squareQuantile m C L) := by
  let q := squareQuantile m C L
  have hq : 0 ≤ q := squareQuantile_nonneg m hC h₀ hL
  let A := {r : ℝ | 0 ≤ r ∧ (multivariateGaussian m C).real {y | r < ‖y‖} ≤ exp (-L)}
  have hm : √q ∈ A := by
    refine ⟨sqrt_nonneg _,?_⟩
    have hh : {y : Vec ι | √q < ‖y‖} = {y | q < ‖y‖^2} := by
      ext y
      change √q < ‖y‖ ↔ q < ‖y‖^2
      rw [← sq_lt_sq₀ (sqrt_nonneg q) (norm_nonneg y),sq_sqrt hq]
    rw [hh]
    exact squareQuantile_tail m hC h₀ hL
  apply IsLeast.csInf_eq
  refine ⟨hm,?_⟩
  intro r hr
  apply (sqrt_le_left hr.1).mpr
  unfold squareQuantile
  apply csInf_le
  · exact ⟨0,fun _ h => h.1⟩
  · refine ⟨sq_nonneg _,?_⟩
    have hh : {y : Vec ι | r^2 < ‖y‖^2} = {y | r < ‖y‖} := by
      ext y
      exact sq_lt_sq₀ hr.1 (norm_nonneg y)
    rw [hh]
    exact hr.2

/-- In the covariance eigenbasis each physical displacement component
contributes its square divided by one minus twice tilt times variance.
This expression includes components with zero variance. -/
theorem matrixBound_formula (m : Vec ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (L : ℝ) :
    let a := hC.isHermitian.eigenvalues
    let z := eigenMean m hC
    matrixBound m hC L = sInf {y | ∃ h, admissible a h ∧
      (L+Spectral.logMoment a 0 h)/h + (∑ i, (z i)^2/(1-2*h*a i))=y} := by
  dsimp only
  let a := hC.isHermitian.eigenvalues
  let z := eigenMean m hC
  have hid {h : ℝ} (hd : admissible a h) :
      kernelMass m hC+(L+Spectral.logMoment a (scaledMean m hC) h)/h =
      (L+Spectral.logMoment a 0 h)/h+∑ i, (z i)^2/(1-2*h*a i) := by
    have hc (i : ι) :
        h*(if a i=0 then (z i)^2 else 0) +
          (1/(1-2*h*a i)-1)*(scaledMean m hC i)^2/2 = h*((z i)^2/(1-2*h*a i)) := by
      change h*(if a i=0 then (z i)^2 else 0)+(1/(1-2*h*a i)-1)*(z i/√(a i))^2/2=_
      by_cases hz : a i=0
      · simp [hz]
      · rw [ite_eq_right hz,div_pow,sq_sqrt (show 0≤a i from hC.eigenvalues_nonneg i),mul_zero,zero_add]
        have hfrac : 1/(1-2*h*a i)-1=2*h*a i/(1-2*h*a i) := by
          field_simp [(hd.2 i).ne']
          ring
        rw [hfrac]
        let D := 1-2*h*a i
        change 2*h*a i/D*((z i)^2/a i)/2=h*((z i)^2/D)
        have hD : D ≠ 0 := (hd.2 i).ne'
        field_simp [hz,hD]
    have hsum : h*kernelMass m hC + Spectral.logMoment a (scaledMean m hC) h =
        Spectral.logMoment a 0 h+h*(∑ i, (z i)^2/(1-2*h*a i)) := by
      dsimp [kernelMass,Spectral.logMoment]
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hh := hc i
      change h*(if a i=0 then (z i)^2 else 0)+(-log (1-2*h*a i)/2+
        (1/(1-2*h*a i)-1)*(scaledMean m hC i)^2/2) =
        (-log (1-2*h*a i)/2+(1/(1-2*h*a i)-1)*(0:ι→ℝ) i^2/2)+h*((z i)^2/(1-2*h*a i))
      simp only [Pi.zero_apply,zero_pow (by decide : 2≠0),mul_zero,zero_div,add_zero]
      linarith
    apply (mul_left_inj' hd.1.ne').mp
    rw [add_mul,add_mul,div_mul_cancel₀ _ hd.1.ne',div_mul_cancel₀ _ hd.1.ne']
    linarith
  unfold matrixBound bound
  congr 1
  ext y
  constructor <;> rintro ⟨h,hh,he⟩ <;> exact ⟨h,hh,by first | exact (hid hh).symm.trans he | exact (hid hh).trans he⟩

theorem uniform_matrix_sandwich {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ L₀ > 0, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Vec ι)
      {C : Matrix ι ι ℝ} (hC : C.PosSemidef), C≠0 → ∀ {L : ℝ}, L₀ ≤ L →
      (1-ε)*matrixBound m hC L ≤ squareQuantile m C L ∧ squareQuantile m C L ≤ matrixBound m hC L := by
  obtain ⟨L₀,h₀,H⟩ := uniform_sandwich hε hε'
  refine ⟨L₀,h₀,?_⟩
  intro i _ _ m C hC hn L hL
  rw [squareQuantile_spectral m hC]
  exact H _ _ hC.eigenvalues_nonneg (eigenvalue_pos hC hn) (kernelMass_nonneg m hC) hL

variable (I : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    (m : (n : ℕ) → Vec (I n)) (C : (n : ℕ) → Matrix (I n) (I n) ℝ)
    (hC : ∀ n, (C n).PosSemidef) (hn : ∀ n, C n ≠ 0)
include hC hn

theorem matrix_square_level_stability (L L' : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hr : Tendsto (fun n => L' n/L n) atTop (𝓝 1)) :
    Tendsto (fun n => squareQuantile (m n) (C n) (L' n)/squareQuantile (m n) (C n) (L n))
      atTop (𝓝 1) := by
  simp only [squareQuantile_spectral _ (hC _)]
  exact level_stability I _ _ _ (fun n => (hC n).eigenvalues_nonneg) (fun n => eigenvalue_pos (hC n) (hn n))
    (fun n => kernelMass_nonneg (m n) (hC n)) L L' hL hr

/-- Stability of the upper quantile of the norm in the units of the
observation space, including degenerate covariance directions. -/
theorem matrix_level_stability (L L' : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hr : Tendsto (fun n => L' n/L n) atTop (𝓝 1)) :
    Tendsto (fun n => normQuantile (m n) (C n) (L' n)/normQuantile (m n) (C n) (L n))
      atTop (𝓝 1) := by
  have hL' : Tendsto L' atTop atTop := by
    refine (hr.pos_mul_atTop zero_lt_one hL).congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  have H := (continuous_sqrt.tendsto 1).comp (matrix_square_level_stability I m C hC hn L L' hL hr)
  rw [sqrt_one] at H
  refine H.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0,hL'.eventually_gt_atTop 0] with n h hn'
  rw [normQuantile_eq_sqrt _ (hC n) (hn n) h,normQuantile_eq_sqrt _ (hC n) (hn n) hn']
  exact sqrt_div (squareQuantile_nonneg _ (hC n) (hn n) hn') _

end
end ConfidenceBalls.TraceQuantile
