module

public import ConfidenceBalls.RawBoundedChar

/-! A characteristic-function inequality for a possibly uncentered
projection under its true law, expressed through its central moments. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

theorem projection_characteristic {d : ℕ} (Q : Measure (V d)) [IsProbabilityMeasure Q]
    (t : V d) (n : ℕ) (hmem : MemLp (fun x => ⟪x,t⟫) 3 Q)
    (hsmall : ∫ x, (⟪x,t⟫-∫ y, ⟪y,t⟫ ∂Q)^2 ∂Q≤2) :
    let D x := ⟪x,t⟫-∫ y, ⟪y,t⟫ ∂Q
    ‖charFun Q t‖^n≤exp ((n:ℝ)*(-(∫ x, D x^2 ∂Q)/2+4*(∫ x, |D x|^3 ∂Q))) := by
  let Y (x : V d) := ⟪x,t⟫
  let m := ∫ x,Y x ∂Q
  let D x := Y x-m
  have hD : Measurable D := by dsimp [D,Y];fun_prop
  let M := Q.map D
  let _ : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  have hmem' : MemLp D 3 Q := hmem.sub (memLp_const _)
  have hM : MemLp (fun x : ℝ => ⟪x,(1:ℝ)⟫) 3 M := by
    change MemLp _ 3 (Q.map D)
    apply (memLp_map_measure_iff (by fun_prop) hD.aemeasurable).mpr
    convert hmem' using 1
    ext x
    simp
  have hy : ∫ x, D x ∂Q=0 := by
    dsimp only [D,m]
    rw [integral_sub (hmem.integrable (by norm_num)) (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]
  have hzero : (∫ x, ⟪x,(1:ℝ)⟫ ∂M)=0 := by
    rw [show M=Q.map D from rfl,integral_map hD.aemeasurable (by fun_prop)]
    simpa using hy
  have h₂ : moment2 M 1=∫ x,D x^2 ∂Q := by
    rw [moment2,show M=Q.map D from rfl,integral_map hD.aemeasurable (by fun_prop)]
    simp
  have h₃ : moment3 M 1=∫ x,|D x|^3 ∂Q := by
    rw [moment3,show M=Q.map D from rfl,integral_map hD.aemeasurable (by fun_prop)]
    simp
  have hh := pow_le_pow_left₀ (norm_nonneg _) (row_characteristic M 1 hM hzero (h₂.trans_le hsmall)) n
  rw [← Real.exp_nat_mul,h₂,h₃] at hh
  rw [projection_modulus Q t m]
  exact hh

end
end ConfidenceBalls.Raw
