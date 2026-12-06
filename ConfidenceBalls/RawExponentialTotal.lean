module

public import ConfidenceBalls.RawTotal

/-! The smoothed sample mean in physical coordinates when r of the
original n rows have been set aside for an independent covariance pilot. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

def ObservedExponential (d n r : ℕ) (L η K e : ℝ) : Prop :=
  ∀ (Q : Measure (V d)) [IsProbabilityMeasure Q], IsotropicRow Q η → ExponentialRow Q K →
    ∀ (θ : V d) (A : V d→L[ℝ] V d) E, MeasurableSet E →
      observedMean (Q.map (fun x => θ+A x)) A (n-r) L E≤
        ENNReal.ofReal (exp e)*physicalReference θ A n E+ENNReal.ofReal (exp (-2*L))

theorem exponential_total_at {d n r : ℕ} {D L η K e : ℝ} (hD : 0≤D) (hL : 2≤L)
    (hd : (d:ℝ)≤D*L) (hN : 0<n-r) (hr : (n:ℝ)/((n-r:ℕ):ℝ)≤2) (he : e≤L)
    (H : ∀ (Q : Measure (V d)) [IsProbabilityMeasure Q], IsotropicRow Q η → ExponentialRow Q K →
      ∀ (m : V d) (A : V d→L[ℝ] V d) E, MeasurableSet E →
      observedMean (Q.map (fun x => m+A x)) A (n-r) L E≤ENNReal.ofReal (exp e)*physicalReference m A (n-r) E+ENNReal.ofReal (exp (-5*L))) :
    ObservedExponential d n r L η K (e+shapeCost D*L*((n:ℝ)/((n-r:ℕ):ℝ)-1)) := by
  intro Q hQ hc hp m A E hE
  have hh := total_budget hN (Nat.sub_le _ _) hD (by linarith only [hL]) hd hr he _ m A (H Q hc hp m A) hE
  apply hh.trans
  rw [add_assoc]
  apply add_le_add_right
  have ht := ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith only [hL] : -5*L≤-4*L))
  apply (add_le_add_right ht _).trans
  rw [← two_mul,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  apply ENNReal.ofReal_le_ofReal
  rw [show -2*L=2*L+(-4*L) by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [hL,add_one_le_exp (2*L)]) (exp_nonneg _)

theorem physical_exponential_weak {d n r : ℕ→ℕ} {L η : ℕ→ℝ} {D K : ℝ} (hD : 0≤D) (hL : Tendsto L atTop atTop)
    (hn : ∀ᶠ i in atTop,0<n i) (hd : ∀ᶠ i in atTop,(d i:ℝ)≤D*L i) (hη₀ : ∀ᶠ i in atTop,0≤η i)
    (hη : Tendsto η atTop (𝓝 0)) (hr : Tendsto (fun i => (r i:ℝ)/(n i:ℝ)) atTop (𝓝 0))
    (hg : Tendsto (fun i => L i/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ e : ℕ→ℝ,Tendsto (fun i => e i/L i) atTop (𝓝 0) ∧ ∀ᶠ i in atTop,ObservedExponential (d i) (n i) (r i) (L i) (η i) K (e i) := by
  let N i := n i-r i
  have hratio := remaining_ratio hn hr
  have hN : ∀ᶠ i in atTop,0<N i := hratio.1.mono fun _ hi => Nat.sub_pos_of_lt hi
  obtain ⟨e,he,H⟩ := observed_exponential_weak (K := K) hD hL hN hd hη₀ hη (substitute_remaining hn hr hg)
  let u i := (n i:ℝ)/(N i:ℝ)-1
  have hu : Tendsto u atTop (𝓝 0) := by simpa only [u,N,sub_self] using hratio.2.2.sub_const 1
  refine ⟨fun i => e i+shapeCost D*L i*u i,?_,?_⟩
  · have hh := he.add (hu.const_mul (shapeCost D))
    simp only [mul_zero,add_zero] at hh
    apply hh.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with i hi;field_simp [hi.ne']
  · filter_upwards [H,hL.eventually_ge_atTop 2,hN,hd,hratio.2.2.eventually_le_const (by norm_num : (1:ℝ)<2),
      he.eventually_le_const zero_lt_one] with i hi hl hni hd' hri hei
    exact exponential_total_at hD hl hd' hni hri (by simpa only [one_mul] using (div_le_iff₀ (by linarith only [hl])).1 hei) hi

theorem physical_exponential_strong {d n r : ℕ→ℕ} {L η : ℕ→ℝ} {D K : ℝ} (hD : 0≤D) (hL : Tendsto L atTop atTop)
    (hn : ∀ᶠ i in atTop,0<n i) (hd : ∀ᶠ i in atTop,(d i:ℝ)≤D*L i) (hη₀ : ∀ᶠ i in atTop,0≤η i)
    (hη : Tendsto (fun i => L i*η i) atTop (𝓝 0)) (hr : Tendsto (fun i => L i*((r i:ℝ)/(n i:ℝ))) atTop (𝓝 0))
    (hg : Tendsto (fun i => L i^9/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ e : ℕ→ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ i in atTop,ObservedExponential (d i) (n i) (r i) (L i) (η i) K (e i) := by
  let N i := n i-r i
  have hr' : Tendsto (fun i => (r i:ℝ)/(n i:ℝ)) atTop (𝓝 0) := by
    apply (hr.div_atTop hL).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with i hi;field_simp [hi.ne']
  have hu := split_contact_ratio hn hL hr
  have hratio := remaining_ratio hn hr'
  have hN : ∀ᶠ i in atTop,0<N i := hu.1
  obtain ⟨e,he,H⟩ := observed_exponential_strong (K := K) hD hL hN hd hη₀ hη (substitute_remaining hn hr' hg)
  refine ⟨fun i => e i+shapeCost D*L i*((n i:ℝ)/(N i:ℝ)-1),?_,?_⟩
  · simpa only [N,mul_assoc,mul_zero,add_zero] using he.add (hu.2.const_mul (shapeCost D))
  · filter_upwards [H,hL.eventually_ge_atTop 2,hN,hd,hratio.2.2.eventually_le_const (by norm_num : (1:ℝ)<2),
      he.eventually_le_const zero_lt_one] with i hi hl hni hd' hri hei
    exact exponential_total_at hD hl hd' hni hri (by linarith only [hei,hl]) hi

end
end ConfidenceBalls.Raw
