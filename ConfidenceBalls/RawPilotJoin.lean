module

public import ConfidenceBalls.RawCenterPilot
public import ConfidenceBalls.RawPolyLimit

/-! A genuinely random preliminary center can be computed on independent
raw rows before clipping the remaining rows. All conditional comparisons
are joined at the level of measurable events. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

set_option maxHeartbeats 400000

/-- An independent bad-pilot event incurs one copy of its probability,
uniformly for every subsequent measurable randomized statistic. -/
theorem join_pilot {Ω Ξ Υ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Υ]
    (P : Measure Ω) (Q : Measure Ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F : Ω×Ξ→Υ) (hF : Measurable F) {bad : Set Ω} (hbad : MeasurableSet bad)
    {p a : ℝ≥0∞} (hp : P bad≤p) {E : Set Υ} (hE : MeasurableSet E)
    (hgood : ∀z∉bad, Q ((fun x => F (z,x)) ⁻¹' E)≤a) :
    (P.prod Q).map F E≤a+p := by
  rw [Measure.map_apply hF hE,Measure.prod_apply (hE.preimage hF)]
  calc
    _ ≤ ∫⁻ z, a+bad.indicator (fun _ => (1:ℝ≥0∞)) z ∂P := by
      apply lintegral_mono
      intro z
      change Q ((fun x => F (z,x)) ⁻¹' E)≤a+bad.indicator (fun _ => (1:ℝ≥0∞)) z
      by_cases hz : z∈bad
      · rw [Set.indicator_of_mem hz]
        exact (prob_le_one.trans (le_add_self : (1:ℝ≥0∞)≤a+1))
      · rw [Set.indicator_of_notMem hz,add_zero]
        exact hgood z hz
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const,lintegral_indicator hbad,lintegral_const,setLIntegral_const,measure_univ,mul_one,one_mul]
      exact add_le_add_right hp _

theorem measurable_clipped₂ {d : ℕ} (T : ℝ) :
    Measurable (fun z : V d×V d => clipped z.1 T z.2) := by
  let U := {z : V d×V d | 1+T*√(d:ℝ)<‖z.2-z.1‖}
  have hU : MeasurableSet U := measurableSet_lt measurable_const (by fun_prop)
  exact Measurable.ite hU measurable_fst measurable_snd

theorem shift_clipped {d : ℕ} (a m x : V d) (T : ℝ) :
    clipped a T (m+x)=m+clipped (a-m) T x := by
  have H : m+x∈rejected a T ↔ x∈rejected (a-m) T := by
    unfold rejected
    change 1+T*√(d:ℝ)<‖m+x-a‖ ↔ 1+T*√(d:ℝ)<‖x-(a-m)‖
    rw [show m+x-a=x-(a-m) by abel]
  by_cases hx : x∈rejected (a-m) T
  · rw [clipped,ite_eq_left (H.mpr hx),clipped,ite_eq_left hx]
    abel
  · rw [clipped,ite_eq_right (fun h => hx (H.mp h)),clipped,ite_eq_right hx]

/-- Observable average of clipped rows with a smoothing seed. -/
def clipAverage {d : ℕ} (T : ℝ) (n : ℕ) (L : ℝ) (a : V d) (z : (Fin n→V d)×V d) :=
  (1/√(n:ℝ)) • ((1/√(n:ℝ)) • (∑ i,clipped a T (z.1 i))+√(smoothingVariance (clipRoot d n L T)) • z.2)

attribute [local irreducible] clipped centerPilot blockMedian

theorem measurable_clipAverage {d : ℕ} (T : ℝ) (n : ℕ) (L : ℝ) :
    Measurable (fun z : V d×((Fin n→V d)×V d) => clipAverage T n L z.1 z.2) := by
  let W := V d×((Fin n→V d)×V d)
  have h (i : Fin n) : Measurable (fun z : W => clipped z.1 T (z.2.1 i)) := by
    let g (z : W) : V d×V d := (z.1,z.2.1 i)
    have h₁ : Measurable (fun z : W => z.2.1 i) := (measurable_pi_apply i).comp (measurable_snd.fst : Measurable (fun z : W => z.2.1))
    have hg : Measurable g := measurable_fst.prodMk h₁
    change Measurable ((fun z : V d×V d => clipped z.1 T z.2) ∘ g)
    exact (measurable_clipped₂ (d := d) T).comp hg
  unfold clipAverage
  exact (((Finset.measurable_sum Finset.univ (fun i _ => h i)).const_smul (1/√(n:ℝ))).add (measurable_snd.snd.const_smul (√(smoothingVariance (clipRoot d n L T))))).const_smul (1/√(n:ℝ))

theorem clipAverage_law {d n : ℕ} (Q : Measure (V d)) [IsProbabilityMeasure Q]
    (m a : V d) (T L : ℝ) (hn : 0<n) :
    ((iidLaw (Q.map (fun x => m+x)) n).prod (stdGaussian (V d))).map (clipAverage T n L a)=
    (clippedStatistic Q (a-m) T n L).map (fun y => m+(1/√(n:ℝ)) • y) := by
  let tr (x : V d) := m+x
  let f (z : Fin n→V d) (i : Fin n) := tr (z i)
  have ht : Measurable tr := by dsimp [tr];fun_prop
  have hf : Measurable f := Measurable.of_eval (fun i => ht.comp (measurable_pi_apply i))
  have H := Measure.map_prod_map (iidLaw Q n) (stdGaussian (V d)) (f := f) (g := id) hf measurable_id
  rw [Measure.map_id] at H
  have hclip : Measurable (clipAverage T n L a) := by
    change Measurable ((fun z : V d×((Fin n→V d)×V d) => clipAverage T n L z.1 z.2) ∘ (fun z => (a,z)))
    exact (measurable_clipAverage (d := d) T n L).comp (measurable_const.prodMk measurable_id)
  change ((iidLaw (Q.map tr) n).prod (stdGaussian (V d))).map _=_
  have hprod : Measurable (Prod.map f (id : V d→V d)) := hf.prodMap measurable_id
  have hsum : Measurable (fun z : (Fin n→V d)×V d => (1/√(n:ℝ)) • (∑i,clipped (a-m) T (z.1 i))+√(smoothingVariance (clipRoot d n L T)) • z.2) :=
    ((Finset.measurable_sum Finset.univ (fun i _ => (measurable_clipped (a-m) T).comp ((measurable_pi_apply i).comp measurable_fst))).const_smul (1/√(n:ℝ))).add (measurable_snd.const_smul (√(smoothingVariance (clipRoot d n L T))))
  have hshift : Measurable (fun y : V d => m+(1/√(n:ℝ)) • y) := measurable_const.add (measurable_id.const_smul (1/√(n:ℝ)))
  rw [iidLaw_map Q n tr ht,H,Measure.map_map hclip hprod,clippedStatistic,smoothed_iid_map Q _ _ _ _ (measurable_clipped _ _),Measure.map_map hshift hsum]
  congr 1
  funext z
  let s := 1/√(n:ℝ)
  let v := smoothingVariance (clipRoot d n L T)
  change s • (s • (∑ i,clipped a T (m+z.1 i))+√v • z.2)=m+s • (s • (∑ i,clipped (a-m) T (z.1 i))+√v • z.2)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hs : s*(s*n)=1 := by
    dsimp [s];field_simp [(sqrt_pos.2 hn').ne'];rw [sq_sqrt hn'.le]
  simp only [shift_clipped,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_add,smul_smul,hs]
  module

def pilotClipLaw {d : ℕ} (P : Measure (V d)) (m k n : ℕ) (T L : ℝ) :=
  ((pilotLaw P m k).prod ((iidLaw P n).prod (stdGaussian (V d)))).map
    (fun z => clipAverage T n L (centerPilot m k z.1) z.2)

theorem pilotClip_comparison {d n : ℕ} (Q : Measure (V d)) [IsProbabilityMeasure Q]
    (m k : ℕ) (θ : V d) (T L : ℝ) (hn : 0<n) {c tail fail : ℝ≥0∞}
    (hpilot : pilotLaw (Q.map (fun x => θ+x)) m k {z | 1<‖centerPilot m k z-θ‖}≤fail)
    (hc : ∀a : V d, ‖a‖≤1 → ∀E, MeasurableSet E → clippedStatistic Q a T n L E≤c*stdGaussian (V d) E+tail)
    {E : Set (V d)} (hE : MeasurableSet E) :
    pilotClipLaw (Q.map (fun x => θ+x)) m k n T L E≤c*physicalReference θ (.id ℝ (V d)) n E+tail+fail := by
  let P := Q.map (fun x => θ+x)
  let _ : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let _ : IsProbabilityMeasure (pilotLaw P m k) := by unfold pilotLaw;infer_instance
  let _ : IsProbabilityMeasure (iidLaw P n) := by unfold iidLaw;infer_instance
  let action (z : (Fin (2*k+1)→Fin m→V d)×((Fin n→V d)×V d)) := clipAverage T n L (centerPilot m k z.1) z.2
  let gg (z : (Fin (2*k+1)→Fin m→V d)×((Fin n→V d)×V d)) := (centerPilot m k z.1,z.2)
  have hgg : Measurable gg := ((measurable_centerPilot (d := d) m k).comp measurable_fst).prodMk measurable_snd
  have hact : Measurable action := by
    change Measurable ((fun z : V d×((Fin n→V d)×V d) => clipAverage T n L z.1 z.2) ∘ gg)
    exact (measurable_clipAverage (d := d) T n L).comp hgg
  apply join_pilot (pilotLaw P m k) ((iidLaw P n).prod (stdGaussian (V d))) action hact (measurableSet_lt measurable_const ((measurable_centerPilot m k).sub_const θ).norm) hpilot hE
  intro z hz
  let a := centerPilot m k z
  have ha : ‖a-θ‖≤1 := le_of_not_gt hz
  have hm : Measurable (clipAverage T n L a) := by
    change Measurable ((fun z : V d×((Fin n→V d)×V d) => clipAverage T n L z.1 z.2) ∘ (fun z => (a,z)))
    exact (measurable_clipAverage (d := d) T n L).comp (measurable_const.prodMk measurable_id)
  change ((iidLaw (Q.map (fun x => θ+x)) n).prod (stdGaussian (V d))) ((clipAverage T n L a) ⁻¹' E)≤_
  have hshift : Measurable (fun y : V d => θ+(1/√(n:ℝ)) • y) := measurable_const.add (measurable_id.const_smul (1/√(n:ℝ)))
  rw [← Measure.map_apply hm hE,clipAverage_law Q θ a T L hn,Measure.map_apply hshift hE]
  change _≤c*((stdGaussian (V d)).map (fun y : V d => θ+(1/√(n:ℝ)) • y)) E+tail
  rw [Measure.map_apply hshift hE]
  exact hc _ ha _ (hE.preimage hshift)

end
end ConfidenceBalls.Raw
