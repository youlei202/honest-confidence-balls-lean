module

public import ConfidenceBalls.RawPilotJoin

/-! Polynomial tails with an observable pilot, allowing any translation
of the original row distribution. The same procedure and deterministic
error apply uniformly in that unknown translation. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

theorem poly_coordinate {d : ℕ} (Q : Measure (V d)) [IsProbabilityMeasure Q]
    {η q K : ℝ} (hc : IsotropicRow Q η) (hpoly : PolynomialRow Q q K) (hq : 2≤q) (m : V d) (i : Fin d) :
    let P := Q.map (fun x => m+x)
    MemLp (fun x : V d => x i) 2 P ∧ (∫ x : V d,x i ∂P)=m i ∧ variance (fun x : V d => x i) P≤1+η := by
  let e := EuclideanSpace.single i (1:ℝ)
  let f (x : V d) := x i
  let tr (x : V d) := m+x
  have ht : Measurable tr := by dsimp [tr];fun_prop
  have hf : Measurable f := by dsimp [f];fun_prop
  have he : ‖e‖=1 := by simp [e]
  have hid (x : V d) : ⟪x,e⟫=f x := by simp only [e,f,EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul]
  have hi := (hpoly.directions e he).1
  simp_rw [hid] at hi
  have hi' := integrable_norm_rpow_of_le hf.aestronglyMeasurable (by norm_num : (0:ℝ)≤2) (by linarith : 0≤q) hq
    (by simpa only [Real.norm_eq_abs] using hi)
  have h2 : MemLp f 2 Q := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 (by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hi')
  have hz := hc.centered e
  have hu := hc.upper e
  simp_rw [hid] at hz
  simp only [moment2,hid,he,one_pow,mul_one] at hu
  have htrans : f ∘ tr=fun x => m i+f x := rfl
  change MemLp f 2 (Q.map tr) ∧ (∫ x,f x ∂Q.map tr)=m i ∧ variance f (Q.map tr)≤1+η
  refine ⟨(memLp_map_measure_iff hf.aestronglyMeasurable ht.aemeasurable).2 ?_,?_,?_⟩
  · rw [htrans]
    exact (memLp_const (m i)).add h2
  · rw [integral_map ht.aemeasurable hf.aestronglyMeasurable]
    change (∫ x,m i+f x ∂Q)=_
    rw [integral_add (integrable_const _) (h2.integrable one_le_two),integral_const,probReal_univ,one_smul,hz,add_zero]
  · rw [variance_map hf.aemeasurable ht.aemeasurable,htrans,variance_const_add hf.aestronglyMeasurable,variance_eq_sub h2]
    simp only [Pi.pow_apply,hz,zero_pow (by decide : 2≠0),sub_zero]
    exact hu

/-- Only the sample sizes, truncation and smoothing enter the statistic.
All randomness, including the center pilot, is part of the original
sampling experiment and the independent smoothing seed. -/
theorem physical_clipped {d m n : ℕ} (Q : Measure (V d)) [IsProbabilityMeasure Q]
    (hd : 0<d) (hm : 0<m) (hn : 0<n) (k : ℕ) {η q K T L : ℝ}
    (hc : IsotropicRow Q η) (hpoly : PolynomialRow Q q K) (hq : 2≤q)
    (hsize : 16*(1+η)*(d:ℝ)≤m) (hk : 5*L+log (d:ℝ)≤k) {c tail : ℝ≥0∞}
    (H : ∀a : V d, ‖a‖≤1 → ∀E, MeasurableSet E → clippedStatistic Q a T n L E≤c*stdGaussian (V d) E+tail)
    (θ : V d) {E : Set (V d)} (hE : MeasurableSet E) :
    pilotClipLaw (Q.map (fun x => θ+x)) m k n T L E≤c*physicalReference θ (.id ℝ (V d)) n E+tail+ENNReal.ofReal (exp (-5*L)) := by
  let P := Q.map (fun x => θ+x)
  let _ : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h i := poly_coordinate Q hc hpoly hq θ i
  have hgood := centerPilot_exponential P hd hm k θ (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2) hsize hk
  exact pilotClip_comparison Q m k θ T L hn hgood H hE

end
end ConfidenceBalls.Raw
