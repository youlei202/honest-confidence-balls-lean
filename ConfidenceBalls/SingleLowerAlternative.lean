module

public import ConfidenceBalls.SingleLowerPower
public import ConfidenceBalls.SingleLowerModel

/-! Uniform testing comparison for the alternative witness under free bias.
Condition first on the external response and split according to its true
conditional error, so the two relative entropy costs add. -/

@[expose] public section

namespace ConfidenceBalls.SingleLower

open Set Metric MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal NNReal Topology

noncomputable section

def inflation (τ : ℝ) (S : OneSource.Gram) := max (S.y/τ) 1

private theorem cost_split {τ : ℝ} (hτ : 0 < τ) {S : OneSource.Gram} (hS : OneSource.PD S) :
    let a := OneSource.residual S/τ
    let j := (S.y/τ)/(inflation τ S)
    τ*(a-1-log a)/2 + (S.z/S.y)^2*S.y/2 + τ*(j-1-log j)/2 = OneSource.cost τ S := by
  dsimp only
  have hc : τ*(OneSource.residual S/τ-1-log (OneSource.residual S/τ))/2 +
      (S.z/S.y)^2*S.y/2 = (S.x-τ)/2-τ/2*log (OneSource.residual S/τ) := by
    unfold OneSource.residual
    field_simp [hτ.ne',hS.1.ne']
    ring
  rw [hc,OneSource.cost]
  congr 1
  by_cases hy : S.y < τ
  · rw [inflation,max_eq_right ((div_lt_one hτ).mpr hy).le,div_one,OneSource.oneSide,ite_eq_left hy]
    field_simp [hτ.ne']
  · rw [inflation,max_eq_left ((one_le_div hτ).mpr (le_of_not_gt hy)),
      div_self (div_pos hS.1 hτ).ne',OneSource.oneSide,ite_eq_right hy]
    simp

private theorem split_lintegral {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {f : E → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) {u : ℝ≥0∞} (hg : ∀ x, x ∉ A → x ∉ B → f x ≤ u) :
    ∫⁻ x, f x ∂μ ≤ μ A+μ B+u := by
  have h (x : E) : f x ≤ A.indicator 1 x+B.indicator 1 x+u := by
    by_cases ha : x ∈ A
    · simpa only [indicator_of_mem ha,Pi.one_apply] using (hf x).trans
        (le_add_of_le_of_nonneg (le_add_of_nonneg_right (zero_le : 0 ≤ B.indicator (1:E→ℝ≥0∞) x)) (zero_le : 0 ≤ u))
    by_cases hb : x ∈ B
    · simpa only [indicator_of_notMem ha,indicator_of_mem hb,Pi.one_apply,zero_add] using
        (hf x).trans (le_add_of_nonneg_right (zero_le : 0 ≤ u))
    · simpa [ha,hb] using hg x ha hb
  calc
    _ ≤ _ := lintegral_mono h
    _ = _ := by
      have h₁ : Measurable (A.indicator (1:E→ℝ≥0∞)) := measurable_const.indicator hA
      have h₂ : Measurable (B.indicator (1:E→ℝ≥0∞)) := measurable_const.indicator hB
      have h₃ : Measurable (fun x => A.indicator (1:E→ℝ≥0∞) x+B.indicator (1:E→ℝ≥0∞) x) := h₁.add h₂
      rw [lintegral_add_left h₃,lintegral_add_left h₁,lintegral_indicator_one hA,lintegral_indicator_one hB]
      simp

private theorem true_bad_markov {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {f : E → ℝ≥0∞} (hf : Measurable f) {L r : ℝ} {C : ℝ≥0∞}
    (h : ∫⁻ x, f x ∂μ ≤ C*ee (-L)) :
    μ {x | ee (-r*L) ≤ f x} ≤ C*ee (-(1-r)*L) := by
  apply (meas_ge_le_lintegral_div hf.aemeasurable (ee_pos _).ne' (ee_ne_top _)).trans
  calc
    _ ≤ C*ee (-L)/ee (-r*L) := by gcongr
    _ = C*(ee (-L)*ee (r*L)) := by
      rw [div_eq_mul_inv,← ee_neg,neg_mul,neg_neg,mul_assoc]
    _ = _ := by rw [← ee_add]; congr 2; ring

private theorem extRef_integral {d : ℕ} (s sd sh : ℝ) (κ : Experiment.Rule (Vec d) (Vec d))
    [IsMarkovKernel κ] :
    offsetRisk (extRef s (normalScale sd) (normalScale sh)) κ ⊤ =
      ∫⁻ v, ∫⁻ u, missAt κ (u,v) ∂GaussianIsotropic.affine (s•v) sh ∂normalScale sd := by
  let f (z : Vec d × Vec d) := κ z.2 (Experiment.failure (-z.1) ⊤)
  have he : f = missAt κ ∘ (fun p : Vec d × Vec d => (p.1,p.1+p.2)) := by
    funext p
    simp [f,missAt]
  have hf : Measurable f := he ▸ (measurable_missAt _).comp (by fun_prop)
  change (∫⁻ z, f z ∂((normalScale sd).prod (normalScale sh)).map (externalPair s)) = _
  rw [lintegral_map hf (measurable_externalPair s)]
  have hm' : Measurable (fun z : Vec d × Vec d => f (externalPair s z)) := hf.comp (measurable_externalPair s)
  rw [lintegral_prod _ hm'.aemeasurable]
  apply lintegral_congr
  intro v
  have hm : Measurable (fun u => missAt κ (u,v)) := (measurable_missAt κ).comp (measurable_id.prodMk measurable_const)
  have hleft : Measurable (fun y => f (externalPair s (v,y))) := hf.comp ((measurable_externalPair s).comp (measurable_const.prodMk measurable_id))
  rw [normalScale,GaussianIsotropic.affine,lintegral_map hm (by fun_prop),lintegral_map hleft (by fun_prop)]
  rfl

/-- Under the tilted Gaussian witness the coverage error of every rule is
uniformly small, provided the actual error over every bias is at most
C exp(-L) and the profiled Gram cost is strictly below one. -/
theorem alternative_transfer (k : ℕ → ℕ) (L : ℕ → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hL : Tendsto L atTop atTop) (hk : Tendsto (fun n => (k n : ℝ)/L n) atTop (𝓝 τ))
    {S : OneSource.Gram} (hS : OneSource.PD S) (hc : OneSource.cost τ S < 1)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ κ : Experiment.Rule (Vec (k n)) (Vec (k n)), ∀ [IsMarkovKernel κ],
      (∀ b, offsetRisk (noisePair b) κ ⊤ ≤ C*ee (-(L n))) →
      offsetRisk (altRef (-OneSource.weight S) (normalScale √(OneSource.diagnostic S/τ))
        (normalScale √(OneSource.value S/τ))) κ ⊤ ≤ e n := by
  let c := inflation τ S
  let j : ℝ≥0 := ⟨(S.y/τ)/c,div_nonneg (div_nonneg hS.1.le hτ.le)
    (le_trans zero_le_one (le_max_right _ _))⟩
  let a : ℝ≥0 := ⟨OneSource.residual S/τ,div_nonneg hS.2.le hτ.le⟩
  let p := S.z/S.y
  let vCost := τ*((j:ℝ)-1-log j)/2
  let uCost (y : ℝ) := τ*((a:ℝ)-1-log a)/2 + p^2*y/2
  have hc1 : 1 ≤ c := le_max_right _ _
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have hj : 0 < j := by exact_mod_cast (div_pos (div_pos hS.1 hτ) hc0)
  have ha : 0 < a := by exact_mod_cast (div_pos hS.2 hτ)
  have htot : uCost S.y+vCost < 1 := (cost_split hτ hS).trans_lt hc
  obtain ⟨r,hUr,hVr⟩ := exists_between (show uCost S.y < 1-vCost by linarith)
  have hup : ContinuousAt uCost S.y := by dsimp [uCost]; fun_prop
  have hnear := hup.eventually_lt_const hUr
  have habove : ∀ᶠ y in 𝓝[>] S.y, S.y < y := self_mem_nhdsWithin
  obtain ⟨ybar,hbar,hyc⟩ := (habove.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨eu,heu,hut⟩ := subcritical_tests k L ha (b := p^2*ybar) (by exact hyc)
    hL hk (C := 1) (by norm_num)
  obtain ⟨ev,hev,hvt⟩ := subcritical_tests k L hj (b := 0) (r := 1-r)
    (by change vCost+0/2 < _; linarith) hL hk hC
  let T (n : ℕ) := normalScale (E := Vec (k n)) √(S.y/τ) {v | ybar*L n ≤ ‖v‖^2}
  have ht : Tendsto T atTop (𝓝 0) := norm_upper_concentration k L hτ hS.1 hbar hL hk
  refine ⟨fun n => ev n+T n+eu n,by simpa using (hev.add ht).add heu,?_⟩
  filter_upwards [hut,hvt,hL.eventually_gt_atTop 0] with n hu hv hLn
  intro κ hκ hcov
  let _ := hκ
  let sqc := √c
  have hs : 0 < sqc := sqrt_pos.mpr hc0
  have hsj : sqc*√(j:ℝ)=√(S.y/τ) := by
    rw [← sqrt_mul hc0.le]
    congr 1
    change c*((S.y/τ)/c)=_
    field_simp
  let P := normalScale (E := Vec (k n)) sqc
  let Q := normalScale (E := Vec (k n)) √(S.y/τ)
  let f (v : Vec (k n)) := ∫⁻ u, missAt κ (u,v) ∂stdGaussian (Vec (k n))
  let g (v : Vec (k n)) := ∫⁻ u, missAt κ (u,v) ∂GaussianIsotropic.affine (p•v) √(a:ℝ)
  have hf : Measurable f := (measurable_missAt _).lintegral_prod_left'
  let A := {v | ee (-r*L n) ≤ f v}
  let B := {v : Vec (k n) | ybar*L n ≤ ‖v‖^2}
  have hA : MeasurableSet A := measurableSet_le measurable_const hf
  have hB : MeasurableSet B := measurableSet_le measurable_const (by fun_prop)
  have hPA : P A ≤ C*ee (-(1-r)*L n) :=
    true_bad_markov P hf (inflated_coverage κ hcov hc1)
  have hQA : Q A ≤ ev n := by
    have h := hv sqc hs 0 0 (by simp) (A.indicator 1) (measurable_const.indicator hA)
      (fun x => by by_cases hx : x ∈ A <;> simp [hx]) (by simpa [affine_zero,lintegral_indicator_one hA] using hPA)
    simpa [affine_zero,hsj,Q,lintegral_indicator_one hA] using h
  have hg1 (v : Vec (k n)) : g v ≤ 1 := by
    simpa only [lintegral_const,measure_univ,mul_one] using
      (lintegral_mono (μ := GaussianIsotropic.affine (p•v) √(a:ℝ))
        (f := fun u => missAt κ (u,v)) (g := fun _ => 1) fun _ => prob_le_one)
  have hgood (v : Vec (k n)) (hnA : v ∉ A) (hnB : v ∉ B) : g v ≤ eu n := by
    have hm : ‖p•v - 0‖^2/(1:ℝ)^2 ≤ p^2*ybar*L n := by
      rw [sub_zero,one_pow,div_one,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hnB) (sq_nonneg _)
    have hlow : f v ≤ ee (-r*L n) := le_of_not_ge hnA
    have h := hu 1 zero_lt_one 0 (p•v) hm (fun u => missAt κ (u,v))
      ((measurable_missAt κ).comp (measurable_id.prodMk measurable_const))
      (fun _ => prob_le_one) (by simpa [affine_zero,normalScale_one,f] using hlow)
    simpa [g] using h
  rw [equal_tilt_factorizations hτ hS,extRef_integral]
  exact (split_lintegral Q hA hB hg1 hgood).trans (add_le_add_left (add_le_add_left hQA _) _)

end
end ConfidenceBalls.SingleLower
