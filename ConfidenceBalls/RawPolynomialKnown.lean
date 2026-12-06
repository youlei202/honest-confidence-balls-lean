module

public import ConfidenceBalls.RawPhysicalShape
public import ConfidenceBalls.RawTotal

/-! All-event comparisons for the actual polynomial-tail statistic in
physical coordinates, uniformly over means. The independent location
pilot is included in the original n-row budget. The optional initial row
block can be reserved for estimating the shape. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

def polyMain (d n r : ℕ) (L : ℝ) := n-(r+centerRows d L)

def ObservedPolynomial (d n r : ℕ) (L η ν K T e : ℝ) : Prop :=
  ∀ (Q : Measure (V d)) [IsProbabilityMeasure Q], IsotropicRow Q η → PolynomialRow Q (2+ν) K →
    ∀ (θ : V d) (A : V d≃L[ℝ] V d) E, MeasurableSet E →
      physicalPilotClip (Q.map (fun x => θ+A x)) A (centerLength d) (centerBlocks d L) (polyMain d n r L) T L E≤
        ENNReal.ofReal (exp e)*physicalReference θ A.toContinuousLinearMap n E+ENNReal.ofReal (exp (-2*L))

private theorem sum_tails {L : ℝ} (hL : 2≤L) :
    ENNReal.ofReal (exp (-4*L))+(2*ENNReal.ofReal (exp (-4*L))+ENNReal.ofReal (exp (-5*L)))≤ENNReal.ofReal (exp (-2*L)) := by
  have H := ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith only [hL] : -5*L≤-4*L))
  apply (add_le_add_right (add_le_add_right H _) _).trans
  rw [show ∀ x:ℝ≥0∞,x+(2*x+x)=4*x by intro x;ring]
  rw [show (4:ℝ≥0∞)=ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  apply ENNReal.ofReal_le_ofReal
  rw [show -2*L=2*L+(-4*L) by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [hL,add_one_le_exp (2*L)]) (exp_nonneg _)

theorem polynomial_total_at {d n r : ℕ} {D L η ν K T e : ℝ} (hD : 0≤D) (hν : 0<ν)
    (hL : 2≤L) (hd₀ : 0<d) (hd : (d:ℝ)≤D*L) (hη : η≤1) (hN : 0<polyMain d n r L)
    (hr : (n:ℝ)/(polyMain d n r L:ℝ)≤2) (he : e≤L)
    (H : ∀ (Q : Measure (V d)) [IsProbabilityMeasure Q], IsotropicRow Q η → PolynomialRow Q (2+ν) K →
        ∀a : V d, ‖a‖≤1 → ∀E, MeasurableSet E →
          clippedStatistic Q a T (polyMain d n r L) L E≤ENNReal.ofReal (exp e)*stdGaussian (V d) E+2*ENNReal.ofReal (exp (-4*L))) :
    ObservedPolynomial d n r L η ν K T (e+shapeCost D*L*((n:ℝ)/(polyMain d n r L:ℝ)-1)) := by
  intro Q hQ hc hp θ A E hE
  let N := polyMain d n r L
  let P := physicalPilotClip (Q.map (fun x => θ+A x)) A (centerLength d) (centerBlocks d L) N T L
  have hm : 0<centerLength d := by dsimp [centerLength];omega
  have hh (F) (hF : MeasurableSet F) := physical_pilot_compare Q hd₀ hm hN (centerBlocks d L) hc hp (by linarith only [hν]) (centerLength_size d hη) (centerBlocks_size d L) (H Q hc hp) θ A hF
  have HH := total_budget hN (Nat.sub_le _ _) hD (by linarith only [hL]) hd hr he P θ A.toContinuousLinearMap (tail := 2*ENNReal.ofReal (exp (-4*L))+ENNReal.ofReal (exp (-5*L))) (fun F hF => by simpa only [add_assoc] using hh F hF) hE
  apply HH.trans
  rw [add_assoc]
  exact add_le_add_right (sum_tails hL) _

theorem physical_polynomial_weak {d n r : ℕ→ℕ} {L η : ℕ→ℝ} {D ν K : ℝ}
    (hD : 0≤D) (hν : 0<ν) (hK : 0≤K) (hL : Tendsto L atTop atTop)
    (hn : ∀ᶠ i in atTop,0<n i) (hd₀ : ∀ᶠ i in atTop,0<d i) (hd : ∀ᶠ i in atTop,(d i:ℝ)≤D*L i)
    (hη₀ : ∀ᶠ i in atTop,0≤η i) (hη : Tendsto η atTop (𝓝 0))
    (hr : Tendsto (fun i => (r i:ℝ)/(n i:ℝ)) atTop (𝓝 0))
    (hg : Tendsto (fun i => L i*(d i:ℝ)^(1+1/ν)/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ T e : ℕ→ℝ,Tendsto (fun i => e i/L i) atTop (𝓝 0) ∧ ∀ᶠ i in atTop,ObservedPolynomial (d i) (n i) (r i) (L i) (η i) ν K (T i) (e i) := by
  let N i := polyMain (d i) (n i) (r i) (L i)
  let k i := r i+centerRows (d i) (L i)
  have hc := center_weak_fraction hν hL hd₀ hd hg
  have hk : Tendsto (fun i => (k i:ℝ)/(n i:ℝ)) atTop (𝓝 0) := by
    simpa only [k,Nat.cast_add,add_div,add_zero] using hr.add hc
  have hratio := remaining_ratio hn hk
  have hn' : ∀ᶠ i in atTop,0<N i := hratio.1.mono fun _ hi => Nat.sub_pos_of_lt hi
  obtain ⟨T,e,he,H⟩ := polynomial_weak hD hν hK hL hn' hd₀ hd hη₀ hη (substitute_remaining hn hk hg)
  let u i := (n i:ℝ)/(N i:ℝ)-1
  have hu : Tendsto u atTop (𝓝 0) := by simpa only [u,N,polyMain,k,sub_self] using hratio.2.2.sub_const 1
  refine ⟨T,fun i => e i+shapeCost D*L i*u i,?_,?_⟩
  · have hh := he.add (hu.const_mul (shapeCost D))
    simp only [mul_zero,add_zero] at hh
    apply hh.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with i hi
    field_simp [hi.ne']
  · filter_upwards [H,hL.eventually_ge_atTop 2,hn',hd₀,hd,hη.eventually_le_const zero_lt_one,
      hratio.2.2.eventually_le_const (by norm_num : (1:ℝ)<2),he.eventually_le_const zero_lt_one] with i hi hl hni hdi hd' hηi hri hei
    exact polynomial_total_at hD hν hl hdi hd' hηi hni hri (by simpa only [one_mul] using (div_le_iff₀ (by linarith only [hl])).1 hei) hi

theorem physical_polynomial_strong {d n r : ℕ→ℕ} {L η : ℕ→ℝ} {D ν K : ℝ}
    (hD : 0≤D) (hν : 0<ν) (hK : 0≤K) (hL : Tendsto L atTop atTop)
    (hn : ∀ᶠ i in atTop,0<n i) (hd₀ : ∀ᶠ i in atTop,0<d i) (hd : ∀ᶠ i in atTop,(d i:ℝ)≤D*L i)
    (hη₀ : ∀ᶠ i in atTop,0≤η i) (hη : Tendsto (fun i => L i*η i) atTop (𝓝 0))
    (hr : Tendsto (fun i => L i*((r i:ℝ)/(n i:ℝ))) atTop (𝓝 0))
    (hg : Tendsto (fun i => (L i)^(10+11/ν)/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ T e : ℕ→ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ i in atTop,ObservedPolynomial (d i) (n i) (r i) (L i) (η i) ν K (T i) (e i) := by
  let N i := polyMain (d i) (n i) (r i) (L i)
  let k i := r i+centerRows (d i) (L i)
  have hpow : 3≤10+11/ν := by linarith only [div_pos (by norm_num : (0:ℝ)<11) hν]
  have hc := center_contact_fraction hD hpow hL hd₀ hd hg
  have hk : Tendsto (fun i => L i*((k i:ℝ)/(n i:ℝ))) atTop (𝓝 0) := by
    simpa only [k,Nat.cast_add,add_div,mul_add,add_zero] using hr.add hc
  have hk' : Tendsto (fun i => (k i:ℝ)/(n i:ℝ)) atTop (𝓝 0) := by
    apply (hk.div_atTop hL).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with i hi;field_simp [hi.ne']
  have hu := split_contact_ratio hn hL hk
  have hratio := remaining_ratio hn hk'
  have hn' : ∀ᶠ i in atTop,0<N i := hu.1
  obtain ⟨T,e,he,H⟩ := polynomial_strong hD hν hK hL hn' hd₀ hd hη₀ hη (substitute_remaining hn hk' hg)
  have hη' : Tendsto η atTop (𝓝 0) := by
    apply (hη.div_atTop hL).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with i hi;field_simp [hi.ne']
  refine ⟨T,fun i => e i+shapeCost D*L i*((n i:ℝ)/(N i:ℝ)-1),?_,?_⟩
  · simpa only [N,polyMain,k,mul_assoc,mul_zero,add_zero] using he.add (hu.2.const_mul (shapeCost D))
  · filter_upwards [H,hL.eventually_ge_atTop 2,hn',hd₀,hd,hη'.eventually_le_const zero_lt_one,
      hratio.2.2.eventually_le_const (by norm_num : (1:ℝ)<2),he.eventually_le_const zero_lt_one] with i hi hl hni hdi hd' hηi hri hei
    exact polynomial_total_at hD hν hl hdi hd' hηi hni hri (by linarith only [hei,hl]) hi

end
end ConfidenceBalls.Raw
