module

public import ConfidenceBalls.RawSmoothing
public import Mathlib.MeasureTheory.Measure.Tilted

/-! Exponential tilting of the genuinely sampled iid sum.
Both its normalizer and its characteristic function factor by rows. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def sumLaw (P : Measure E) (n : ℕ) (s : ℝ) :=
  (Measure.pi (fun _ : Fin n => P)).map (fun x => s • ∑ i, x i)

instance (P : Measure E) [IsProbabilityMeasure P] (n : ℕ) (s : ℝ) :
    IsProbabilityMeasure (sumLaw P n s) := by
  constructor
  rw [sumLaw,Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]

def normalizer (P : Measure E) (h : E) := ∫ x, exp ⟪x,h⟫ ∂P

def tilt (P : Measure E) (h : E) := P.tilted (fun x => ⟪x,h⟫)

theorem normalizer_sum (P : Measure E) [IsProbabilityMeasure P] (n : ℕ) (s : ℝ) (h : E) :
    normalizer (sumLaw P n s) h=(normalizer P (s • h))^n := by
  rw [normalizer,sumLaw,integral_map (by fun_prop) (by fun_prop)]
  have he (x : Fin n → E) : exp ⟪s • ∑ i, x i,h⟫=∏ i, exp ⟪x i,s • h⟫ := by
    rw [real_inner_smul_left,sum_inner,Finset.mul_sum,exp_sum]
    simp only [real_inner_smul_right]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin n) (x : E) => exp ⟪x,s • h⟫)]
  simp [normalizer]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem normalized_char (P : Measure E) (h t : E) :
    charFun (tilt P h) t =
      ∫ x, (exp ⟪x,h⟫/normalizer P h : ℝ)*Complex.exp (⟪x,t⟫*Complex.I) ∂P := by
  rw [charFun_apply,tilt,integral_tilted]
  rfl

theorem tilt_sum_char (P : Measure E) [IsProbabilityMeasure P] (n : ℕ) (s : ℝ) (h t : E) :
    charFun (tilt (sumLaw P n s) h) t=(charFun (tilt P (s • h)) (s • t))^n := by
  rw [normalized_char,normalizer_sum,sumLaw,integral_map (by fun_prop) (by fun_prop),normalized_char]
  let M := normalizer P (s • h)
  let f (x : E) := ((exp ⟪x,s • h⟫/M : ℝ):ℂ)*Complex.exp (⟪x,s • t⟫*Complex.I)
  have he (x : Fin n → E) :
      ((exp ⟪s • ∑ i, x i,h⟫/M^n:ℝ):ℂ)*Complex.exp (⟪s • ∑ i, x i,t⟫*Complex.I)=
        ∏ i, f (x i) := by
    simp only [real_inner_smul_left,sum_inner,Finset.mul_sum,exp_sum,Complex.ofReal_sum,
      Finset.sum_mul,Complex.exp_sum,f,Finset.prod_mul_distrib,real_inner_smul_right]
    congr 1
    rw [← Complex.ofReal_prod,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change (∫ x, ((exp ⟪s • ∑ i, x i,h⟫/M^n:ℝ):ℂ)*Complex.exp (⟪s • ∑ i, x i,t⟫*Complex.I)
    ∂Measure.pi (fun _ : Fin n => P))=(∫ x, f x ∂P)^n
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin n) (x : E) => f x)]
  simp

omit [FiniteDimensional ℝ E] in
/-- Centering a tilted row changes the phase but never the modulus
needed for the smoothed density bound. -/
theorem center_char_modulus (P : Measure E) [IsFiniteMeasure P] (m t : E) :
    ‖charFun (P.map (fun x => x-m)) t‖=‖charFun P t‖ := by
  simp_rw [sub_eq_add_neg]
  rw [charFun_map_add_const,Complex.norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

end
end ConfidenceBalls.Raw
