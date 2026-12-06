module

public import ConfidenceBalls.SingleStability

/-! Uniform comparison of all accepted two-study Grams along a sequence
of dimensions. The second bound also applies when the bias grows unboundedly. -/

@[expose] public section

namespace ConfidenceBalls.OneSource

open Real Set Filter
open scoped Topology

noncomputable section

theorem finite_upper_limit {ι : Type*} {l : Filter ι} {a a' u b v h : ι → ℝ} {τ B : ℝ}
    (hτ : 0 < τ) (hB : 0 ≤ B) (ha : Tendsto a l (𝓝 τ)) (ha' : Tendsto a' l (𝓝 τ))
    (hu : Tendsto u l (𝓝 1)) (hb : Tendsto b l (𝓝 B)) (hv : Tendsto v l (𝓝 1))
    (hh : Tendsto h l (𝓝 0)) (hba : ∀ᶠ i in l, 0 ≤ b i) (haa : ∀ᶠ i in l, a' i ≤ a i)
    {w : ℝ} (hw : profile τ B < w) :
    ∀ᶠ i in l, ∀ S : Gram, PD S → splitCost (a i) (a' i) S ≤ u i →
      diagnostic S ≤ 2*Radial.upperRadius (a i) (b i/2) (v i)+h i → value S < w := by
  let t := fun i => 2*Radial.upperRadius (a i) (b i/2) (v i)+h i
  let T := 2*Radial.upperRadius τ (B/2) 1
  let e := fun i => max (a' i/τ) (u i)
  have he : Tendsto e l (𝓝 1) := by
    simpa [e,hτ.ne'] using (ha'.div_const τ).max hu
  have hb' : ∀ᶠ i in l, 0 ≤ b i/2 := hba.mono fun _ hi => by positivity
  have hr := Radial.upperRadius_tendsto ha (hb.div_const 2) hv hτ (by positivity : 0 ≤ B/2) zero_lt_one hb'
  have ht : Tendsto t l (𝓝 T) := by simpa [t,T] using (hr.const_mul 2).add hh
  have hT : 2*τ < T := by
    dsimp [T]
    linarith [Radial.upper_gt_mean hτ (by positivity : 0 ≤ B/2) zero_lt_one]
  have hx : Tendsto (fun i => max (2*τ) ((τ/a' i)*t i)) l (𝓝 T) := by
    simpa [hτ.ne',max_eq_right hT.le] using
      (tendsto_const_nhds (x := 2*τ)).max (((tendsto_const_nhds (x := τ)).div ha' hτ.ne').mul ht)
  have hc : ContinuousOn (fiberValue τ) (Ioi (2*τ)) := by
    simpa using (fiber_concave hτ).continuousOn_interior
  have hy : Tendsto (fun i => e i * fiberValue τ (max (2*τ) ((τ/a' i)*t i))) l
      (𝓝 (profile τ B)) := by
    simpa only [one_mul,profile,T,Function.comp_apply] using (he.mul (((hc T hT).continuousAt
      (Ioi_mem_nhds hT)).tendsto.comp hx))
  filter_upwards [haa,ha'.eventually_const_lt hτ,he.eventually_const_lt zero_lt_one,
    hy.eventually_lt_const hw] with i hi hi' hei hwi
  intro S hS hcost hdiag
  exact (compare_split hS hτ hi' hi hei (le_max_left ..) (le_max_right ..) hcost hdiag).trans_lt hwi

theorem unrestricted_upper_limit {ι : Type*} {l : Filter ι} {a a' u : ι → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (ha' : Tendsto a' l (𝓝 τ)) (hu : Tendsto u l (𝓝 1))
    (haa : ∀ᶠ i in l, a' i ≤ a i) {w : ℝ} (hw : trusted τ < w) :
    ∀ᶠ i in l, ∀ S : Gram, PD S → splitCost (a i) (a' i) S ≤ u i → value S < w := by
  let e := fun i => max (a' i/τ) (u i)
  have he : Tendsto e l (𝓝 1) := by simpa [e,hτ.ne'] using (ha'.div_const τ).max hu
  have hy : Tendsto (fun i => e i * trusted τ) l (𝓝 (trusted τ)) := by
    simpa using he.mul_const (trusted τ)
  filter_upwards [haa,ha'.eventually_const_lt hτ,he.eventually_const_lt zero_lt_one,
    hy.eventually_lt_const hw] with i hi hi' hei hwi
  intro S hS hcost
  have hcomp := compare_split hS hτ hi' hi hei (le_max_left ..) (le_max_right ..) hcost
    (le_refl (diagnostic S))
  exact hcomp.trans_lt ((mul_lt_mul_of_pos_left (fiber_lt_trusted hτ (le_max_left ..)) hei).trans hwi)

end
end ConfidenceBalls.OneSource
