module

public import ConfidenceBalls.SingleUpperGaussian
public import ConfidenceBalls.SingleUpperFiber
public import ConfidenceBalls.Experiment
public import Mathlib.MeasureTheory.Function.Floor

/-! A single measurable ball, honest over arbitrary bias, with joint width
control on every nested bias ball and each fixed-norm shell. -/

@[expose] public section

namespace ConfidenceBalls.SingleUpper

open MeasureTheory ProbabilityTheory Set Real OneSource
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

def bin {k : ℕ} (p : Vec k × Vec k) : ℕ := ⌈‖p.2-p.1‖^2⌉₊

@[fun_prop] theorem measurable_bin {k : ℕ} : Measurable (@bin k) :=
  (show Measurable (fun p : Vec k × Vec k => ‖p.2-p.1‖^2) by fun_prop).nat_ceil

theorem dim_pos {k : ℕ} [NeZero k] {L : ℝ} (hL : 0 < L) : 0 < (k:ℝ)/L :=
  div_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)) hL

theorem dim_le (k : ℕ) {L : ℝ} (hL : 0 < L) : (k:ℝ)/L ≤ ((k+1:ℕ):ℝ)/L :=
  div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hL.le

def weightAt (k : ℕ) [NeZero k] {L : ℝ} (hL : 0 < L) (j : ℕ) : ℝ :=
  (exists_weight (dim_pos (k := k) hL) (dim_le k hL) (jointLevel L) (j/L)).choose

def binValue (k : ℕ) (L : ℝ) (j : ℕ) : ℝ :=
  finiteValue (k/L) (((k+1:ℕ):ℝ)/L) (jointLevel L) (j/L)

def widthSq (k : ℕ) (L B : ℝ) : ℝ :=
  finiteValue (k/L) (((k+1:ℕ):ℝ)/L) (jointLevel L)
    (2*Radial.upperRadius (((k+1:ℕ):ℝ)/L) (B/2) (diagLevel L)+1/L)

def report {k : ℕ} [NeZero k] {L : ℝ} (hL : 0 < L) (p : Vec (k+1) × Vec (k+1)) :
    Vec (k+1) × ℝ≥0∞ :=
  (p.1 + (weightAt k hL (bin p)) • (p.2-p.1),
    ENNReal.ofReal (√(L*binValue k L (bin p))))

theorem measurable_report {k : ℕ} [NeZero k] {L : ℝ} (hL : 0 < L) :
    Measurable (@report k _ L hL) := by
  have hw := (measurable_of_countable (weightAt k hL)).comp (@measurable_bin (k+1))
  have hr := (measurable_of_countable (fun j => ENNReal.ofReal (√(L*binValue k L j)))).comp
    (@measurable_bin (k+1))
  exact (measurable_fst.add (hw.smul (measurable_snd.sub measurable_fst))).prodMk hr

def rule (k : ℕ) [NeZero k] {L : ℝ} (hL : 0 < L) :
    Experiment.Rule (Vec (k+1) × Vec (k+1)) (Vec (k+1)) := Kernel.deterministic (report hL) (measurable_report hL)

instance (k : ℕ) [NeZero k] {L : ℝ} (hL : 0 < L) : IsMarkovKernel (rule k hL) := by
  unfold rule
  infer_instance

theorem affine_loss {k : ℕ} (L w : ℝ) (x v : Vec k) :
    ‖x+w • (v-x)‖^2/L = loss (gram L x v) w := by
  rw [norm_add_sq_real,real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,loss,diagnostic_gram]
  dsimp only [gram]
  ring

theorem covers_if_good {k : ℕ} [NeZero k] (θ : Vec (k+1)) {L : ℝ} (hL : 0 < L)
    (p : Vec (k+1) × Vec (k+1))
    (hPD : PD (observedGram L θ p))
    (hc : jointCost (k/L) (((k+1:ℕ):ℝ)/L) (observedGram L θ p) ≤ jointLevel L) :
    edist (report hL p).1 θ ≤ (report hL p).2 := by
  let S := observedGram L θ p
  let w := weightAt k hL (bin p)
  have he : (p.2-θ)-(p.1-θ) = p.2-p.1 := by abel
  have hd : diagnostic S = ‖p.2-p.1‖^2/L := by
    rw [show diagnostic S=‖(p.2-θ)-(p.1-θ)‖^2/L from diagnostic_gram ..,he]
  have hbin : diagnostic S ≤ (bin p:ℝ)/L := by
    rw [hd]
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) hL.le
  obtain ⟨V,hV,hVd,hVc,_,hVl⟩ := extend_joint (dim_pos (k := k) hL) (dim_pos (k := k+1) hL) hPD hbin
  have hw := (exists_weight (dim_pos (k := k) hL) (dim_le k hL) (jointLevel L) ((bin p:ℝ)/L)).choose_spec V
    ⟨hV,hVc.trans hc,hVd⟩
  have hbound : loss S w ≤ binValue k L (bin p) := (hVl w).trans hw
  have he' : (report hL p).1-θ = (p.1-θ)+w • ((p.2-θ)-(p.1-θ)) := by
    change p.1 + w • (p.2-p.1) - θ = _
    rw [he]
    abel
  rw [edist_dist,dist_eq_norm,he']
  apply ENNReal.ofReal_le_ofReal
  apply le_sqrt_of_sq_le
  rw [mul_comm L,← div_le_iff₀ hL,affine_loss]
  exact hbound

theorem width_if_good {k : ℕ} [NeZero k] {L B : ℝ} (hL : 0 < L) (b : Vec (k+1))
    (p : Vec (k+1) × Vec (k+1)) (hB : ‖b‖^2/L ≤ B)
    (hg : ‖p.2-p.1‖^2/L ≤ 2*Radial.upperRadius (((k+1:ℕ):ℝ)/L) (‖b‖^2/(2*L)) (diagLevel L)) :
    (report hL p).2 ≤ ENNReal.ofReal (√(L*widthSq k L B)) := by
  have h0 : 0 ≤ ‖b‖^2/L := by positivity
  have hk : (‖b‖^2/(2*L)) ≤ B/2 := by
    rw [show ‖b‖^2/(2*L)=(‖b‖^2/L)/2 by ring]
    linarith
  have hq := (Radial.upper_strictMono_bias (dim_pos (k := k+1) hL) (diagLevel_pos hL)).monotoneOn
    (show 0 ≤ ‖b‖^2/(2*L) by positivity) (show 0 ≤ B/2 by linarith) hk
  have hb : (bin p:ℝ)/L ≤ ‖p.2-p.1‖^2/L+1/L := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (sq_nonneg ‖p.2-p.1‖)).le hL.le
  apply ENNReal.ofReal_le_ofReal
  apply sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ hL.le
  apply finiteValue_mono (dim_pos (k := k) hL) (dim_le k hL) (jointLevel L)
  linarith only [hb,hg,hq]

/-- Every parameter shares this same deterministic rule, with an explicit
finite-sample probability budget for failure of coverage or width. -/
theorem valid_ball {k : ℕ} [NeZero k] {L : ℝ} (hL : 0 < L) (B : ℝ) :
    Experiment.valid (fun p : Vec (k+1) × Vec (k+1) => law p.1 p.2) Prod.fst
      (rule k hL) {p | ‖p.2‖^2/L ≤ B} (ENNReal.ofReal (√(L*widthSq k L B))) (ENNReal.ofReal (exp (-L))) := by
  rintro ⟨θ,b⟩ hB
  let a := ((k+1:ℕ):ℝ)/L
  let a' := (k:ℝ)/L
  let J := {p | ¬ (PD (observedGram L θ p) ∧ jointCost a' a (observedGram L θ p) ≤ jointLevel L)}
  let D := {p : Vec (k+1) × Vec (k+1) | 2*Radial.upperRadius a (‖b‖^2/(2*L)) (diagLevel L) ≤ ‖p.2-p.1‖^2/L}
  rw [rule,Measure.deterministic_comp_eq_map,Measure.map_apply (measurable_report hL)
    (Experiment.measurable_failure _ _)]
  refine (measure_mono (t := J ∪ D) ?_).trans ((measure_union_le J D).trans ?_)
  · intro p hp
    by_contra hnot
    have h := not_or.mp hnot
    have hc : PD (observedGram L θ p) ∧ jointCost a' a (observedGram L θ p) ≤ jointLevel L :=
      not_not.mp h.1
    have hcov := covers_if_good θ hL p hc.1 hc.2
    have hdiag : ‖p.2-p.1‖^2/L < 2*Radial.upperRadius a (‖b‖^2/(2*L)) (diagLevel L) := lt_of_not_ge h.2
    have hrad := width_if_good hL b p hB hdiag.le
    exact hp.elim (not_lt.mpr hcov) (not_lt.mpr hrad)
  · have hJ := joint_bad θ b hL
    have hD := diagnostic_bad θ b hL (diagLevel_pos hL)
    rw [diagnostic_budget hL] at hD
    refine (add_le_add hJ hD).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

theorem honest {k : ℕ} [NeZero k] {L : ℝ} (hL : 0 < L) :
    Experiment.valid (fun p : Vec (k+1) × Vec (k+1) => law p.1 p.2) Prod.fst (rule k hL)
      Set.univ ⊤ (ENNReal.ofReal (exp (-L))) := by
  intro p _
  apply Experiment.valid_mono (valid_ball hL (‖p.2‖^2/L)) (Subset.rfl) le_top p
  exact (le_refl (‖p.2‖^2/L))

/-- Finite-sample radius for the honest experiment, uniform at each actual bias
scale B and achieved by one measurable procedure across all scales. -/
theorem radius_upper {k : ℕ} [NeZero k] {L : ℝ} (hL : 0 < L) (B : ℝ) :
    Experiment.radius (fun p : Vec (k+1) × Vec (k+1) => law p.1 p.2) Prod.fst
      Set.univ {p | ‖p.2‖^2/L ≤ B} (ENNReal.ofReal (exp (-L))) ≤ ENNReal.ofReal (√(L*widthSq k L B)) :=
  sInf_le ⟨rule k hL,inferInstance,honest hL,valid_ball hL B⟩

theorem radius_upper_shell {k : ℕ} [NeZero k] {L : ℝ} (hL : 0 < L) (B : ℝ) :
    Experiment.radius (fun p : Vec (k+1) × Vec (k+1) => law p.1 p.2) Prod.fst
      Set.univ {p | ‖p.2‖^2/L = B} (ENNReal.ofReal (exp (-L))) ≤ ENNReal.ofReal (√(L*widthSq k L B)) :=
  (Experiment.radius_mono Subset.rfl (fun _ hp => le_of_eq hp) _).trans (radius_upper hL B)

end
end ConfidenceBalls.SingleUpper
