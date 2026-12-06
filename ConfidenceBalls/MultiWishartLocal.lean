module

public import ConfidenceBalls.MultiWishartConcentration

/-! Local two-sided large-deviation bounds for central Gaussian Grams.
The finite-sample error is explicit, including the probability charged
by the tilted model to the specified box. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

def slope (G T : Matrix ι ι ℝ) := (∑i,∑j, |(G⁻¹-T⁻¹) i j|)/2

theorem slope_nonneg (G T : Matrix ι ι ℝ) : 0≤slope G T := by unfold slope;positivity

theorem score_error {G T H : Matrix ι ι ℝ} (hT : T.PosDef) {ε : ℝ} (hbox : H∈box T ε) :
    |score T G H+divergence G T|≤slope G T*ε := by
  let A := G⁻¹-T⁻¹
  have he : score T G H+divergence G T= -((A*(H-T)).trace)/2 := by
    rw [← neg_eq_iff_eq_neg.mpr (score_at_target (G := G) hT)]
    unfold score;dsimp [A]; rw [Matrix.mul_sub,Matrix.trace_sub]; ring
  rw [he,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hs : |(A*(H-T)).trace| ≤ (∑i,∑j,|A i j|)*ε := by
    rw [Matrix.trace]
    change |∑ i,∑j, A i j*(H j i-T j i)|≤_
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hbox j i) (abs_nonneg _)
  change _≤(∑i,∑j, |A i j|)/2*ε
  linarith

/-- Eventwise change of law, including arbitrary subsets of the Gram
box. The bounds therefore also apply to decisions based on the full
sample and independent randomization. -/
theorem local_change [Nonempty ρ] {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef)
    {ε : ℝ} {E : Set (ρ → ι → ℝ)} (hE : MeasurableSet E) (hbox : E ⊆ empirical ⁻¹' box T ε) :
    let d : ℝ := Fintype.card ρ
    ENNReal.ofReal (exp (-d*(divergence G T+slope G T*ε))) * rows ρ T E ≤ rows ρ G E ∧
    rows ρ G E ≤ ENNReal.ofReal (exp (-d*(divergence G T-slope G T*ε))) * rows ρ T E := by
  let d : ℝ := Fintype.card ρ
  have hd : 0≤d := Nat.cast_nonneg _
  rw [← wishart_tilt (ρ := ρ) hT hG,withDensity_apply _ hE]
  constructor
  · rw [← setLIntegral_const]
    apply setLIntegral_mono' hE
    intro X hX; apply ENNReal.ofReal_le_ofReal;apply exp_le_exp.mpr
    have h := (abs_le.mp (score_error (G := G) hT (hbox hX))).1
    change -d*(divergence G T+slope G T*ε)≤d*score T G (empirical X)
    linarith [mul_le_mul_of_nonneg_left h hd]
  · rw [← setLIntegral_const]
    apply setLIntegral_mono' hE
    intro X hX; apply ENNReal.ofReal_le_ofReal;apply exp_le_exp.mpr
    have h := (abs_le.mp (score_error (G := G) hT (hbox hX))).2
    change d*score T G (empirical X)≤ -d*(divergence G T-slope G T*ε)
    linarith [mul_le_mul_of_nonneg_left h hd]

theorem local_probability [Nonempty ρ] {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef)
    {ε : ℝ} (hε : 0<ε) :
    let d : ℝ := Fintype.card ρ
    let P := (rows ρ G).real (empirical ⁻¹' box T ε)
    exp (-d*(divergence G T+slope G T*ε))*(1-varianceSum T/(d*ε^2)) ≤ P ∧
    P ≤ exp (-d*(divergence G T-slope G T*ε)) := by
  let d : ℝ := Fintype.card ρ
  let b : Set (ρ → ι → ℝ) := empirical ⁻¹' box T ε
  have hm : MeasurableSet (b : Set (ρ→ι→ℝ)) := measurable_empirical (measurable_box T ε)
  obtain ⟨hl,hu⟩ := local_change hG hT hm (Subset.rfl : b ⊆ empirical ⁻¹' box T ε)
  have hc := box_failure (ρ := ρ) hT.posSemidef hε
  change (rows ρ T).real bᶜ≤varianceSum T/(d*ε^2) at hc
  rw [measureReal_compl hm,probReal_univ] at hc
  have hr := ENNReal.toReal_mono (measure_ne_top (rows ρ G) b) hl
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_nonneg _)] at hr
  have hs := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (rows ρ T) b)) hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_nonneg _)] at hs
  constructor
  · exact (mul_le_mul_of_nonneg_left (by linarith only [hc] : 1-varianceSum T/(d*ε^2)≤(rows ρ T).real b)
      (exp_nonneg _)).trans hr
  · exact hs.trans ((mul_le_mul_of_nonneg_left (measureReal_le_one (μ := rows ρ T)) (exp_nonneg _)).trans_eq (mul_one _))

/-- The probability exponent for one fixed target, with an arbitrarily
small prescribed error and an explicitly chosen positive box radius.
This includes the target at exactly unit cost. -/
theorem local_exponent {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) {η : ℝ} (hη : 0<η) :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε : ℝ, 0<ε → ε≤ε₀ → ∃ d₀ : ℕ, ∀ d : ℕ, d₀≤d →
      exp (-(d:ℝ)*(divergence G T+η)) ≤ (rows (Fin d) G).real (empirical ⁻¹' box T ε) ∧
      (rows (Fin d) G).real (empirical ⁻¹' box T ε) ≤ exp (-(d:ℝ)*(divergence G T-η)) := by
  let K := slope G T
  have hK : 0≤K := slope_nonneg _ _
  let ε₀ := η/(2*(K+1))
  have h0 : 0<ε₀ := by dsimp [ε₀];positivity
  refine ⟨ε₀,h0,?_⟩
  intro ε hε he
  have hk : K*ε≤η/2 := by
    have ht := (le_div_iff₀ (by positivity : 0<2*(K+1))).mp he
    linarith
  obtain ⟨d₀,hd₀⟩ := exists_nat_ge (max (2*varianceSum T/ε^2) (2*log 2/η))
  refine ⟨d₀+1,fun d hd=>?_⟩
  have hn : 0<d := by omega
  let _ : NeZero d := ⟨hn.ne'⟩
  have hd' : (d₀:ℝ)≤d := by exact_mod_cast (show d₀≤d by omega)
  have hv : 2*varianceSum T/ε^2≤d := ((le_max_left ..).trans hd₀).trans hd'
  have hl : 2*log 2/η≤d := ((le_max_right ..).trans hd₀).trans hd'
  have hv' : varianceSum T/((d:ℝ)*ε^2)≤1/2 := (div_le_iff₀ (by positivity)).mpr
    (by linarith [(div_le_iff₀ (sq_pos_of_pos hε)).mp hv])
  have hl' : log 2 ≤ d*(η/2) := by linarith [(div_le_iff₀ hη).mp hl]
  obtain ⟨hlo,hup⟩:=local_probability (ρ := Fin d) hG hT hε
  simp only [Fintype.card_fin] at hlo hup
  constructor
  · apply le_trans _ hlo
    apply (le_trans _ (mul_le_mul_of_nonneg_left (by linarith only [hv'] : (1:ℝ)/2≤1-varianceSum T/(d*ε^2)) (exp_nonneg _)))
    rw [show (1:ℝ)/2=exp (-log 2) by rw [exp_neg,exp_log (by norm_num)];norm_num,← exp_add]
    apply exp_le_exp.mpr
    change -(d:ℝ)*(divergence G T+η)≤ -(d:ℝ)*(divergence G T+K*ε)+ -log 2
    linarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg d)]
  · apply hup.trans
    apply exp_le_exp.mpr
    change -(d:ℝ)*(divergence G T-K*ε)≤_
    linarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg d),mul_nonneg (Nat.cast_nonneg d) hη.le]

end
end ConfidenceBalls.MultiGaussian
