module

public import ConfidenceBalls.RawGaussianShape
public import ConfidenceBalls.RawObserved
public import ConfidenceBalls.RawAllocation

/-! The Gaussian reference after sample splitting has the covariance of
the original n-row mean. The loss of pilot rows is controlled explicitly,
including at the finer contact scale. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

theorem physical_split_compare {d n N : ℕ} (hN : 0<N) (hNn : N≤n) {D L : ℝ} (hD : 0≤D) (hL : 0<L)
    (hd : (d:ℝ)≤D*L) (hclose : (n:ℝ)/(N:ℝ)≤2) (m : V d) (A : V d→L[ℝ] V d) {E : Set (V d)} (hE : MeasurableSet E) :
    physicalReference m A N E≤ENNReal.ofReal (exp (shapeCost D*L*((n:ℝ)/N-1)))*physicalReference m A n E+
      ENNReal.ofReal (exp (-5*L)) := by
  let c : ℝ≥0 := ⟨(n:ℝ)/N,by positivity⟩
  let ε := (n:ℝ)/N-1
  let f (z : V d) := m+(1/√(n:ℝ)) • A z
  have hf : Measurable f := by dsimp [f];fun_prop
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hn' : (0:ℝ)<n := by exact_mod_cast hN.trans_le hNn
  have hε : 0≤ε := sub_nonneg.mpr ((one_le_div hN').2 (by exact_mod_cast hNn))
  have hv : 0<c := by change 0<(n:ℝ)/N;positivity
  have he : physicalReference m A N=(GaussianIsotropic.affine 0 √(c:ℝ)).map f := by
    rw [GaussianIsotropic.affine,Measure.map_map hf (by fun_prop),physicalReference]
    congr 1
    funext w
    change m+(1/√(N:ℝ)) • A w=m+(1/√(n:ℝ)) • A (0+√((n:ℝ)/N) • w)
    rw [zero_add,map_smul,smul_smul,sqrt_div hn'.le]
    congr 2
    field_simp [(sqrt_pos.2 hn').ne',(sqrt_pos.2 hN').ne']
  have hh := affine_comparison hD hL hd (0:V d) hv (by apply sqrt_le_iff.mpr;constructor;norm_num;change (n:ℝ)/N≤2^2;linarith only [hclose]) (by simp) (hE.preimage hf)
  rw [norm_zero] at hh
  have hcost := affineError_inflation hD hL.le hd hε
  have hc : 1+ε=(c:ℝ) := by change 1+((n:ℝ)/N-1)=(n:ℝ)/N;ring
  rw [hc] at hcost
  rw [he,Measure.map_apply hf hE]
  change _≤_*((stdGaussian (V d)).map f) E+_
  rw [Measure.map_apply hf hE]
  apply hh.trans (add_le_add_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)) _) _)
  nlinarith only [hcost,mul_nonneg (by positivity : 0≤2*(d:ℝ)) hε]

theorem total_budget {d n N : ℕ} (hN : 0<N) (hNn : N≤n) {D L e : ℝ} (hD : 0≤D) (hL : 0<L)
    (hd : (d:ℝ)≤D*L) (hclose : (n:ℝ)/(N:ℝ)≤2) (he : e≤L)
    (P : Measure (V d)) (m : V d) (A : V d→L[ℝ] V d) {tail : ℝ≥0∞}
    (H : ∀ F, MeasurableSet F → P F≤ENNReal.ofReal (exp e)*physicalReference m A N F+tail)
    {E : Set (V d)} (hE : MeasurableSet E) :
    P E≤ENNReal.ofReal (exp (e+shapeCost D*L*((n:ℝ)/N-1)))*physicalReference m A n E+
      ENNReal.ofReal (exp (-4*L))+tail := by
  have hh := physical_split_compare hN hNn hD hL hd hclose m A hE
  apply (H _ hE).trans (add_le_add_left ((mul_le_mul_right hh _).trans ?_) _)
  rw [mul_add,← mul_assoc,← ENNReal.ofReal_mul (exp_nonneg _),← ENNReal.ofReal_mul (exp_nonneg _),← exp_add,← exp_add]
  exact add_le_add_right (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith only [he]))) _

theorem split_contact_ratio {n k : ℕ→ℕ} {L : ℕ→ℝ} (hn : ∀ᶠ i in atTop,0<n i)
    (hL : Tendsto L atTop atTop)
    (h : Tendsto (fun i => L i*((k i:ℝ)/(n i:ℝ))) atTop (𝓝 0)) :
    let N i := n i-k i
    (∀ᶠ i in atTop,0<N i) ∧ Tendsto (fun i => L i*((n i:ℝ)/(N i:ℝ)-1)) atTop (𝓝 0) := by
  have hk : Tendsto (fun i => (k i:ℝ)/(n i:ℝ)) atTop (𝓝 0) := by
    apply (h.div_atTop hL).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with i hi
    field_simp [hi.ne']
  have hr := remaining_ratio hn hk
  refine ⟨hr.1.mono (fun _ hi => Nat.sub_pos_of_lt hi),?_⟩
  have H := h.mul hr.2.2
  rw [zero_mul] at H
  apply H.congr'
  filter_upwards [hn,hr.1] with i hni hi
  have hni' : (n i:ℝ)≠0 := by exact_mod_cast hni.ne'
  have hi' : (k i:ℝ)<n i := by exact_mod_cast hi
  rw [Nat.cast_sub hi.le]
  field_simp [hni',(sub_pos.mpr hi').ne'];ring

end
end ConfidenceBalls.Raw
