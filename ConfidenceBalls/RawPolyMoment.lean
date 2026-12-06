module

public import ConfidenceBalls.RawBoundedComparison
public import Mathlib.Analysis.MeanInequalities

/-! Polynomial directional moments imply a sharp norm-moment bound and
control of clipped moments on a rare event, without coordinate independence. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

structure PolynomialRow {d : ℕ} (P : Measure (V d)) (q K : ℝ) : Prop where
  directions : ∀ u : V d, ‖u‖=1 →
    Integrable (fun x => |⟪x,u⟫|^q) P ∧ ∫ x, |⟪x,u⟫|^q ∂P≤K

private theorem square_rpow (x q : ℝ) : (x^2)^(q/2)=|x|^q := by
  rw [← sq_abs,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _)]
  congr 1
  norm_num
  ring

theorem poly_norm_moment {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    {q K : ℝ} (hd : 0<d) (hq : 2≤q) (hP : PolynomialRow P q K) :
    Integrable (fun x => ‖x‖^q) P ∧ ∫ x,‖x‖^q ∂P≤K*(√(d:ℝ))^q := by
  have H (i : Fin d) : Integrable (fun x : V d => |x i|^q) P ∧ ∫ x,|x i|^q ∂P≤K := by
    have hh := hP.directions (EuclideanSpace.single i (1:ℝ)) (by simp)
    simpa only [EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul] using hh
  have Dom (x : V d) : ‖x‖^q≤(d:ℝ)^(q/2-1)*∑ i,|x i|^q := by
    have hh := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (f := fun i : Fin d => (x i)^2) Finset.univ
      (by linarith : 1≤q/2) (fun _ _ => sq_nonneg _)
    rw [← EuclideanSpace.real_norm_sq_eq,square_rpow,abs_of_nonneg (norm_nonneg _)] at hh
    simpa only [Finset.card_univ,Fintype.card_fin,square_rpow] using hh
  have hI : Integrable (fun x : V d => ∑ i, |x i|^q) P := integrable_finsetSum _ (fun i _ => (H i).1)
  have hc : 0≤(d:ℝ)^(q/2-1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdom := hI.const_mul ((d:ℝ)^(q/2-1))
  have hi : Integrable (fun x : V d => ‖x‖^q) P := hdom.mono' (by fun_prop)
    (ae_of_all _ fun x => (by simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)] using Dom x))
  refine ⟨hi,(integral_mono hi hdom Dom).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (H i).1)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (H i).2)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  apply (mul_le_mul_of_nonneg_left hs hc).trans_eq
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  rw [show (√(d:ℝ))^q=(d:ℝ)^(q/2) by
    rw [sqrt_eq_rpow,← rpow_mul hd'.le];congr 1;ring]
  rw [show (d:ℝ)^(q/2-1)*((d:ℝ)*K)=K*((d:ℝ)^(q/2-1)*(d:ℝ)^((1:ℝ))) by rw [Real.rpow_one];ring,
    ← Real.rpow_add hd',sub_add_cancel]

private theorem fractional_split {q j T y : ℝ} (hy : 0≤y) (hT : 0<T)
    (hj : 0≤j) (hjq : j≤q) : y^j≤T^j+T^(j-q)*y^q := by
  rcases le_total y T with h|h
  · exact (rpow_le_rpow hy h hj).trans (le_add_of_nonneg_right (mul_nonneg (rpow_nonneg hT.le _) (rpow_nonneg hy _)))
  · have hy' := hT.trans_le h
    have H := Real.rpow_le_rpow_of_nonpos hT h (sub_nonpos.mpr hjq)
    have H' := mul_le_mul_of_nonneg_right H (rpow_nonneg hy q)
    rw [← rpow_add hy',sub_add_cancel] at H'
    exact H'.trans (le_add_of_nonneg_left (rpow_nonneg hT.le j))

/-- The order-j moment on a rare event is bounded using a free truncation
threshold T and an order-q moment under the *original* law. -/
theorem event_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω→ℝ} (hf : Measurable f) {q j T K : ℝ} (hT : 0<T) (hj : 0≤j) (hjq : j≤q)
    (hI : Integrable (fun x => |f x|^q) P) (hM : ∫ x,|f x|^q ∂P≤K)
    {A : Set Ω} (_hA : MeasurableSet A) :
    (∫ x in A, |f x|^j ∂P)≤T^j*P.real A + T^(j-q)*K := by
  have hD : Integrable (fun x => T^j+T^(j-q)*|f x|^q) P :=
    (integrable_const _).add (hI.const_mul _)
  have H x := fractional_split (y := |f x|) (abs_nonneg _) hT hj hjq
  have hi : Integrable (fun x => |f x|^j) P := hD.mono' (by fun_prop)
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) j)] using H x))
  apply (integral_mono hi.integrableOn hD.integrableOn H).trans
  rw [integral_add (integrable_const _) (hI.integrableOn.const_mul _),setIntegral_const,integral_const_mul,smul_eq_mul,mul_comm (P.real A)]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hT.le _)
  exact (setIntegral_le_integral hI (ae_of_all _ fun x => rpow_nonneg (abs_nonneg _) _)).trans hM

end
end ConfidenceBalls.Raw
