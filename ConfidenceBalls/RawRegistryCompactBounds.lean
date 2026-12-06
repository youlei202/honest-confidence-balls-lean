module

public import ConfidenceBalls.RawRegistryDesignMetric

/-! Positive definiteness on a compact set of study covariances supplies
the two uniform spectral bounds used by the iid pilot. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix MultiGaussian MultiFace

noncomputable section

theorem compact_study_bounds (C : Set (Full (Fin 2))) (hC : IsCompact C) (hne : C.Nonempty)
    (hPD : ∀ G ∈ C, G.PosDef) :
    ∃ lo > 0, ∃ top ≥ 0, ∀ {d : ℕ} (p : StudyDesign d), block p ∈ C → BoundedStudy p lo top := by
  classical
  let U := {x : Fin 3 → ℝ | ∑ i, x i ^ 2 = 1}
  have hU : IsCompact U := by
    let box := univ.pi (fun _ : Fin 3 => Icc (-1 : ℝ) 1)
    have compactBox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have closedU : IsClosed U := isClosed_eq (by fun_prop) continuous_const
    apply compactBox.of_isClosed_subset closedU
    intro x hx i _
    have hle := Finset.single_le_sum (f:=fun j : Fin 3 => x j^2)
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    change ∑ j, x j^2 = 1 at hx
    exact ⟨by nlinarith, by nlinarith⟩
  have hu : U.Nonempty := ⟨![1,0,0], by norm_num [U, Fin.sum_univ_three]⟩
  let q (z : Full (Fin 2) × (Fin 3 → ℝ)) := quadratic (indexed z.1) z.2
  have cont : Continuous q := by unfold q quadratic indexed; fun_prop
  have pos (z) (hz : z ∈ C ×ˢ U) : 0 < q z := by
    have hvec : z.2 ≠ 0 := by
      intro h
      have eq := hz.2
      change ∑ i, z.2 i^2 = 1 at eq
      simp [h] at eq
    have h := Gram.loss_pos ((hPD _ hz.1).submatrix studyId.symm.injective) hvec
    simpa only [q, quadratic, indexed, Gram.loss, dotProduct, mulVec, Finset.mul_sum, mul_assoc] using h
  obtain ⟨low, hlow, hmin⟩ := (hC.prod hU).exists_isMinOn (hne.prod hu) cont.continuousOn
  obtain ⟨high, hhigh, hmax⟩ := (hC.prod hU).exists_isMaxOn (hne.prod hu) cont.continuousOn
  refine ⟨q low, pos low hlow, q high, (pos high hhigh).le, ?_⟩
  intro d p hp x
  by_cases hzero : x = 0
  · simp [hzero, quadratic]
  let S := ∑ i, x i^2
  have hS : 0 < S := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hzero
    exact (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (f:=fun j => x j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  let c := (√S)⁻¹
  have hc : 0 < c^2 := sq_pos_of_pos (inv_pos.mpr (sqrt_pos.mpr hS))
  have scale : c^2*S = 1 := by dsimp only [c]; rw [inv_pow, sq_sqrt hS.le, inv_mul_cancel₀ hS.ne']
  let y i := c*x i
  have hy : y ∈ U := by
    change ∑ i, (c*x i)^2 = 1
    simpa only [mul_pow, ← Finset.mul_sum] using (show c^2*S=1 from scale)
  have qscale : q (block p, y) = c^2*quadratic p.covariance x := by
    change quadratic (indexed (block p)) y = _
    rw [indexed_block]
    simp only [quadratic, y, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hmin' := isMinOn_iff.mp hmin (block p, y) ⟨hp, hy⟩
  have hmax' := isMaxOn_iff.mp hmax (block p, y) ⟨hp, hy⟩
  rw [qscale] at hmin' hmax'
  have cancel (w : ℝ) : c^2*(w*S) = w := by rw [mul_left_comm, scale, mul_one]
  exact ⟨(mul_le_mul_iff_right₀ hc).mp ((cancel _).trans_le hmin'),
    (mul_le_mul_iff_right₀ hc).mp (hmax'.trans_eq (cancel _).symm)⟩

end
end ConfidenceBalls.Raw.Registry
