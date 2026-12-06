module

public import ConfidenceBalls.SingleUpperPivots
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Joint probability calibration in the two independent Gaussian samples. -/

@[expose] public section

namespace ConfidenceBalls.SingleUpper

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

def law {k : ℕ} (θ b : Vec k) : Measure (Vec k × Vec k) :=
  (normal θ).prod (normal (θ+b))

instance {k : ℕ} (θ b : Vec k) : IsProbabilityMeasure (law θ b) := by
  unfold law
  infer_instance

def gram {k : ℕ} (L : ℝ) (x v : Vec k) : OneSource.Gram :=
  ⟨‖x‖^2/L, ⟪x,v⟫/L, ‖v‖^2/L⟩

def observedGram {k : ℕ} (L : ℝ) (θ : Vec k) (p : Vec k × Vec k) : OneSource.Gram :=
  gram L (p.1-θ) (p.2-θ)

theorem normal_translate {k : ℕ} (a b : Vec k) :
    MeasurePreserving (fun x : Vec k => a+x) (normal b) (normal (a+b)) := by
  let f (x : Fin k → ℝ) (i : Fin k) := a i + x i
  have hf : MeasurePreserving f (GaussianNorm.law (fun i => b i))
      (GaussianNorm.law (fun i => (a+b) i)) := by
    refine measurePreserving_pi _ _ (f := fun i x => a i + x) ?_
    intro i
    exact ⟨by fun_prop, by rw [gaussianReal_map_const_add,add_comm]; rfl⟩
  refine ⟨by fun_prop,?_⟩
  rw [normal, normal, ← hf.map_eq, Measure.map_map (by fun_prop) hf.measurable,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem normal_is_shift {k : ℕ} (m : Vec k) :
    normal m = (stdGaussian (Vec k)).map (fun z => m+z) := by
  simpa only [add_zero,normal_zero] using (normal_translate m (0 : Vec k)).map_eq.symm

theorem shift_noise {k : ℕ} (θ b : Vec k) :
    MeasurePreserving (fun p : Vec k × Vec k => (θ+p.1,θ+p.2))
      ((stdGaussian (Vec k)).prod (normal b)) (law θ b) := by
  have h := (normal_translate θ (0 : Vec k)).prod (normal_translate θ b)
  simp only [add_zero,normal_zero] at h
  unfold law
  convert h using 1
  funext ⟨x,y⟩
  rfl

theorem diagnostic_gram {k : ℕ} (L : ℝ) (x v : Vec k) :
    OneSource.diagnostic (gram L x v) = ‖v-x‖^2/L := by
  rw [norm_sub_sq_real,real_inner_comm x v]
  dsimp [OneSource.diagnostic,gram]
  ring

theorem residual_gram {k : ℕ} {L : ℝ} (hL : 0 < L) (x v : Vec k) (hv : v ≠ 0) :
    OneSource.residual (gram L x v) = (pivots x v).2/L := by
  dsimp [OneSource.residual,gram,pivots,projectionSquare]
  field_simp [hL.ne',norm_ne_zero_iff.mpr hv]

theorem cost_gram {k : ℕ} {L : ℝ} (hL : 0 < L) (x v : Vec (k+1)) (hv : v ≠ 0) :
    L*jointCost (k/L) (((k+1:ℕ):ℝ)/L) (gram L x v) =
      (pivots x v).1/2+L*central (k/L) ((pivots x v).2/L) +
        L*OneSource.oneSide (((k+1:ℕ):ℝ)/L) (‖v‖^2/L) := by
  rw [jointCost,residual_gram hL x v hv]
  change L*((‖x‖^2/L-↑k/L)/2-↑k/L/2*log _+_) = _
  dsimp only [gram]
  unfold central
  rw [show (pivots x v).2 = ‖x‖^2-(pivots x v).1 from rfl]
  field_simp [hL.ne']
  ring

@[fun_prop] theorem measurable_cost_gram {k : ℕ} (a' a L : ℝ) :
    Measurable (fun p : Vec k × Vec k => jointCost a' a (gram L p.1 p.2)) := by
  unfold jointCost OneSource.residual gram
  fun_prop

theorem ae_positive {k : ℕ} [NeZero k] (b : Vec (k+1)) {L : ℝ} (hL : 0 < L) :
    ∀ᵐ p ∂(stdGaussian (Vec (k+1))).prod (normal b), OneSource.PD (gram L p.1 p.2) := by
  have hm : MeasurableSet {p : Vec (k+1) × Vec (k+1) | OneSource.PD (gram L p.1 p.2)} := by
    unfold OneSource.PD OneSource.residual gram
    exact (measurableSet_lt measurable_const (show Measurable (fun p : Vec (k+1) × Vec (k+1) => ‖p.2‖^2/L) by fun_prop)).inter
      (measurableSet_lt measurable_const (show Measurable (fun p : Vec (k+1) × Vec (k+1) => ‖p.1‖^2/L-(⟪p.1,p.2⟫/L)^2/(‖p.2‖^2/L)) by fun_prop))
  apply (Measure.ae_prod_iff_ae_ae hm).2
  apply (Measure.ae_ae_comm hm).2
  filter_upwards [normal_ae_ne_zero b] with v hv
  filter_upwards [perpendicular_positive v hv] with x hx
  exact ⟨div_pos (sq_pos_of_pos (norm_pos_iff.mpr hv)) hL,
    (residual_gram hL x v hv).symm ▸ div_pos hx hL⟩

theorem joint_moment {k : ℕ} [NeZero k] (b : Vec (k+1)) {L h : ℝ}
    (hL : 0 < L) (hh : 0 < h) (hh' : h < 1) :
    ∫⁻ p, ENNReal.ofReal (exp (h*(L*jointCost (k/L) (((k+1:ℕ):ℝ)/L) (gram L p.1 p.2))))
      ∂(stdGaussian (Vec (k+1))).prod (normal b) ≤ ENNReal.ofReal (2/(1-h))^3 := by
  let M := ENNReal.ofReal (2/(1-h))
  let A (v : Vec (k+1)) := ENNReal.ofReal (exp (h*(L*OneSource.oneSide (((k+1:ℕ):ℝ)/L) (‖v‖^2/L))))
  let F (p : Vec (k+1) × Vec (k+1)) :=
    ENNReal.ofReal (exp (h*(L*jointCost (k/L) (((k+1:ℕ):ℝ)/L) (gram L p.1 p.2))))
  have mA : Measurable A := by dsimp [A]; fun_prop
  have mF : Measurable F := by dsimp [F]; fun_prop
  change (∫⁻ p, F p ∂_) ≤ M^3
  rw [lintegral_prod_symm' F mF]
  calc
    _ ≤ ∫⁻ v, M^2 * A v ∂normal b := by
      apply lintegral_mono_ae
      filter_upwards [normal_ae_ne_zero b] with v hv
      let g (x : Vec (k+1)) := ENNReal.ofReal (exp (h*((pivots x v).1/2+
        L*central (k/L) ((pivots x v).2/L))))
      have he (x : Vec (k+1)) : F (x,v) = g x * A v := by
        dsimp only [F,g,A]
        rw [cost_gram hL x v hv,mul_add,exp_add,ENNReal.ofReal_mul (exp_nonneg _)]
      simp_rw [he]
      rw [lintegral_mul_const' (A v) g ENNReal.ofReal_ne_top]
      exact mul_le_mul_left (pair_moment v hv hL hh hh') _
    _ ≤ _ := by
      rw [lintegral_const_mul _ mA, pow_succ]
      exact mul_le_mul_right (normal_norm_moment b hL hh hh') _

def tilt (L : ℝ) := L/(1+L)
def jointLevel (L : ℝ) := (L+log 2+3*log (2*(1+L)))/(tilt L*L)
def diagLevel (L : ℝ) := 1+log 2/L

theorem tilt_pos {L : ℝ} (hL : 0 < L) : 0 < tilt L := div_pos hL (by linarith)

theorem tilt_lt_one {L : ℝ} (hL : 0 < L) : tilt L < 1 :=
  (div_lt_one (by linarith : 0 < 1+L)).2 (by linarith)

theorem diagLevel_pos {L : ℝ} (hL : 0 < L) : 0 < diagLevel L := by
  dsimp [diagLevel]
  positivity [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem joint_budget {L : ℝ} (hL : 0 < L) :
    (2/(1-tilt L))^3/exp (tilt L*(L*jointLevel L)) = exp (-L)/2 := by
  have ht := tilt_pos hL
  have ha : 0 < 1+L := by linarith
  have hM : 2/(1-tilt L) = 2*(1+L) := by
    unfold tilt
    field_simp
    ring
  have he : tilt L*(L*jointLevel L) = L+log 2+3*log (2*(1+L)) := by
    unfold jointLevel
    field_simp
  rw [hM,he,exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<2),
    show (3:ℝ)*log (2*(1+L)) = ↑(3:ℕ)*log (2*(1+L)) by norm_num,
    exp_nat_mul,exp_log (by positivity),exp_neg]
  field_simp

theorem diagnostic_budget {L : ℝ} (hL : 0 < L) : exp (-L*diagLevel L) = exp (-L)/2 := by
  have he : -L*diagLevel L = -L-log 2 := by unfold diagLevel; field_simp; ring
  rw [he,exp_sub,exp_log (by norm_num : (0:ℝ)<2)]

theorem measurable_bad {k : ℕ} (a' a L u : ℝ) (θ : Vec k) :
    MeasurableSet {p | ¬ (OneSource.PD (observedGram L θ p) ∧ jointCost a' a (observedGram L θ p) ≤ u)} := by
  let e (p : Vec k × Vec k) := (p.1-θ,p.2-θ)
  have he : Measurable e := by dsimp [e]; fun_prop
  have hs : MeasurableSet {p : Vec k × Vec k | OneSource.PD (gram L p.1 p.2)} :=
    (measurableSet_lt measurable_const (show Measurable (fun p : Vec k × Vec k => ‖p.2‖^2/L) by fun_prop)).inter
      (measurableSet_lt measurable_const (show Measurable (fun p : Vec k × Vec k =>
        ‖p.1‖^2/L-(⟪p.1,p.2⟫/L)^2/(‖p.2‖^2/L)) by fun_prop))
  exact ((hs.inter (measurableSet_le (measurable_cost_gram a' a L) measurable_const)).preimage he).compl

/-- Uniform joint calibration for all locations and all auxiliary displacements. -/
theorem joint_bad {k : ℕ} [NeZero k] (θ b : Vec (k+1)) {L : ℝ} (hL : 0 < L) :
    (law θ b) {p | ¬ (OneSource.PD (observedGram L θ p) ∧
      jointCost (k/L) (((k+1:ℕ):ℝ)/L) (observedGram L θ p) ≤ jointLevel L)}
      ≤ ENNReal.ofReal (exp (-L)/2) := by
  let a := ((k+1:ℕ):ℝ)/L
  let a' := (k:ℝ)/L
  let h := tilt L
  let M := ENNReal.ofReal (2/(1-h))
  let μ := (stdGaussian (Vec (k+1))).prod (normal b)
  let F (p : Vec (k+1) × Vec (k+1)) := ENNReal.ofReal (exp (h*(L*jointCost a' a (gram L p.1 p.2))))
  let e := ENNReal.ofReal (exp (h*(L*jointLevel L)))
  have mF : Measurable F := by dsimp [F]; fun_prop
  have h0 : 0 < h := tilt_pos hL
  have h1 : h < 1 := tilt_lt_one hL
  rw [← (shift_noise θ b).map_eq, Measure.map_apply (shift_noise θ b).measurable (measurable_bad _ _ _ _ _)]
  refine (measure_mono_ae (t := {p | e ≤ F p}) ?_).trans ?_
  · filter_upwards [ae_positive b hL] with p hp
    intro hbad
    have H : ¬(OneSource.PD (gram L p.1 p.2) ∧ jointCost a' a (gram L p.1 p.2) ≤ jointLevel L) := by
      simpa [observedGram,a,a',Set.mem_preimage,Set.mem_ofPred,add_sub_cancel_left] using hbad
    have hu := le_of_lt (lt_of_not_ge (fun hl => H ⟨hp,hl⟩))
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu hL.le) h0.le))
  · have hb := meas_ge_le_lintegral_div (μ := μ) mF.aemeasurable
      (ε := e) (ENNReal.ofReal_ne_zero_iff.mpr (exp_pos _)) ENNReal.ofReal_ne_top
    calc
      _ ≤ _ := hb
      _ ≤ M^3/e := ENNReal.div_le_div_right (joint_moment b hL h0 h1) e
      _ = _ := by
        dsimp only [M,e,h]
        rw [← ENNReal.ofReal_pow (by positivity [sub_pos.mpr h1]) 3,
          ← ENNReal.ofReal_div_of_pos (exp_pos _),joint_budget hL]

/-- Observable contrast calibration on the same pair of vector observations. -/
theorem diagnostic_bad {k : ℕ} [NeZero k] (θ b : Vec k) {L u : ℝ} (hL : 0 < L) (hu : 0 < u) :
    (law θ b) {p | 2*Radial.upperRadius (k/L) (‖b‖^2/(2*L)) u ≤ ‖p.2-p.1‖^2/L} ≤
      ENNReal.ofReal (exp (-L*u)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k)
  let z := fun x : Fin k → ℝ => WithLp.toLp 2 x
  let f := Prod.map z z ∘ e
  have hz (v : Vec k) : MeasurePreserving z (GaussianNorm.law (fun i => v i)) (normal v) :=
    ⟨by dsimp [z]; fun_prop,rfl⟩
  have hf : MeasurePreserving f (StudyDifference.experiment (fun i => θ i) (fun i => b i) 1 1)
      (law θ b) :=
    ((hz θ).prod (hz (θ+b))).comp (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k)
      (fun i => gaussianReal (θ i) 1) (fun i => gaussianReal ((θ+b) i) 1))
  have hs := StudyDifference.observed_tail (fun i => θ i) (fun i => b i)
    (s := 1) (t := 1) (by norm_num) hL hu
  rw [← ofReal_measureReal (measure_ne_top _ _),← hf.map_eq, map_measureReal_apply hf.measurable
    (measurableSet_le measurable_const (show Measurable (fun p : Vec k × Vec k => ‖p.2-p.1‖^2/L) by fun_prop))]
  apply ENNReal.ofReal_le_ofReal
  convert hs using 2
  ext p
  change 2*Radial.upperRadius ((k:ℝ)/L) (‖b‖^2/(2*L)) u ≤ ‖(f p).2-(f p).1‖^2/L ↔ _
  rw [le_div_iff₀ hL]
  have hb : ‖b‖^2=GaussianNorm.normSq (fun i => b i) := EuclideanSpace.real_norm_sq_eq b
  have hd : ‖(f p).2-(f p).1‖^2 = GaussianNorm.normSq (fun i => (p i).2-(p i).1) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hb,hd]
  simp only [Set.mem_ofPred_eq,NNReal.coe_one,Fintype.card_fin]
  rw [show (1:ℝ)+1=2 by norm_num, div_div]
  ring_nf

end
end ConfidenceBalls.SingleUpper
