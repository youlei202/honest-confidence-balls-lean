module

public import ConfidenceBalls.RawBoundedProjection

/-! The characteristic estimate needed for a clipped row after a genuine
exponential tilt, using its original variance and directional range. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

theorem projection_modulus {d : ℕ} (Q : Measure (V d)) [IsProbabilityMeasure Q]
    (t : V d) (m : ℝ) :
    ‖charFun Q t‖=‖charFun (Q.map (fun x => ⟪x,t⟫-m)) (1:ℝ)‖ := by
  let Y (x : V d) := ⟪x,t⟫
  have he : charFun Q t=charFun (Q.map Y) 1 := by
    simpa only [Measure.map_id,id_eq,Y] using charFun_map_eq_charFun_map_inner_one (μ := Q) (Y := id) (by fun_prop) t
  have hQ : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff (by dsimp [Y];fun_prop)).mpr inferInstance
  rw [he,← center_char_modulus (Q.map Y) m 1,Measure.map_map (by fun_prop) (by dsimp [Y];fun_prop)]
  rfl

/-- A quantitative bound for the characteristic modulus of an exponentially
tilted bounded projection. All moment and range assumptions refer to the
original measure `P`. -/
theorem bounded_tilt_char {d : ℕ} (P : Measure (V d)) [IsProbabilityMeasure P]
    (h t : V d) (n : ℕ) {k B : ℝ} (hk : ∀ᵐ x ∂P, |⟪x,h⟫|≤k)
    (hB : ∀ᵐ x ∂P, |⟪x,t⟫|≤B) (hmean : ∫ x, ⟪x,t⟫ ∂P=0)
    (hsmall : exp (2*k)*moment2 P t≤2) :
    ‖charFun (tilt P h) t‖^n≤
      exp ((n:ℝ)*((-exp (-2*k)/2+8*B*exp (2*k))*moment2 P t)) := by
  let Q := tilt P h
  let Y (x : V d) := ⟪x,t⟫
  have hY : Measurable Y := by dsimp [Y];fun_prop
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_tilted (bounded_weights P (by fun_prop) hk).1
  let m := ∫ x, Y x ∂Q
  let D x := Y x-m
  have hD : Measurable D := hY.sub_const _
  let M := Q.map D
  let _ : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  have hB' : ∀ᵐ x ∂Q, |Y x|≤B := (tilted_absolutelyContinuous _ _).ae_le hB
  have hmem : MemLp Y 3 Q := MemLp.of_bound hY.aestronglyMeasurable B
    (by simpa only [Real.norm_eq_abs] using hB')
  have hmem' : MemLp D 3 Q := hmem.sub (memLp_const _)
  have hy : ∫ x, D x ∂Q=0 := by
    dsimp only [D,m]
    rw [integral_sub (hmem.integrable (by norm_num)) (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]
  have hM : MemLp (fun x : ℝ => ⟪x,(1:ℝ)⟫) 3 M := by
    change MemLp _ 3 (Q.map D)
    apply (memLp_map_measure_iff (by fun_prop) hD.aemeasurable).mpr
    convert hmem' using 1
    ext x
    simp
  have hzero : (∫ x, ⟪x,(1:ℝ)⟫ ∂M)=0 := by
    rw [show M=Q.map D from rfl,integral_map hD.aemeasurable (by fun_prop)]
    simpa using hy
  have h₂ : moment2 M 1=∫ x, D x^2 ∂Q := by
    rw [moment2,show M=Q.map D from rfl,integral_map hD.aemeasurable (by fun_prop)]
    simp
  have h₃ : moment3 M 1=∫ x, |D x|^3 ∂Q := by
    rw [moment3,show M=Q.map D from rfl,integral_map hD.aemeasurable (by fun_prop)]
    simp
  obtain ⟨hl,hu,hm⟩ := bounded_centered_moments P (by fun_prop) hY hk hB hmean
  change exp (-2*k)*moment2 P t ≤ ∫ x, D x^2 ∂Q at hl
  change (∫ x, D x^2 ∂Q)≤exp (2*k)*moment2 P t at hu
  change (∫ x, |D x|^3 ∂Q)≤2*B*(exp (2*k)*moment2 P t) at hm
  have hh := pow_le_pow_left₀ (norm_nonneg _) (row_characteristic M 1 hM hzero (h₂.trans_le (hu.trans hsmall))) n
  rw [← Real.exp_nat_mul,h₂,h₃] at hh
  change ‖charFun Q t‖^n≤_
  rw [projection_modulus Q t m]
  apply hh.trans
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  nlinarith only [hl,hm]

end
end ConfidenceBalls.Raw
