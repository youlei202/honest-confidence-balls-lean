module

public import ConfidenceBalls.RawShapeMoments
public import Mathlib.MeasureTheory.Function.Floor

/-! A countable covariance pilot can select rules on an arbitrary supplied
design family. Selection stays in that family even off the good event.
All data dependence factors through rounded observable entries. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology ProbabilityTheory

noncomputable section

abbrev ShapeCode := Fin 3→Fin 3→ℤ

def shapeCode (s : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ShapeCode := fun i j => ⌊A i j/s⌋

theorem measurable_shapeCode (s : ℝ) : Measurable (shapeCode s) := by
  apply Measurable.of_eval;intro i
  apply Measurable.of_eval;intro j
  change Measurable (fun A : Matrix (Fin 3) (Fin 3) ℝ => ⌊A i j/s⌋)
  exact Int.measurable_floor.comp (by fun_prop : Measurable (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j/s))

theorem rounded_entry {s : ℝ} (hs : 0<s) (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    |A i j-s*(shapeCode s A i j:ℤ)|≤s := by
  let z : ℤ := shapeCode s A i j
  have hl : (z:ℝ)≤A i j/s := Int.floor_le _
  have hu : A i j/s<(z:ℝ)+1 := Int.lt_floor_add_one _
  have hl' := (le_div_iff₀ hs).1 hl
  have hu' := (div_lt_iff₀ hs).1 hu
  change |A i j-s*(z:ℝ)|≤s
  exact abs_le.mpr ⟨by linarith only [hl',hs],by linarith only [hu']⟩

def gridFit {S : Type*} (Γ : S→Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) (z : ShapeCode) (p : S) : Prop :=
  ∀i j, |Γ p i j-s*(z i j:ℤ)|≤2*s

def selectShape {S : Type*} (p₀ : S) (Γ : S→Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) (z : ShapeCode) : S := by
  classical
  exact if h : ∃p,gridFit Γ s z p then h.choose else p₀

theorem measurable_selectShape {S : Type*} [MeasurableSpace S] (p₀ : S) (Γ : S→Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) :
    Measurable (selectShape p₀ Γ s) := measurable_of_countable _

theorem selected_error {S : Type*} (p₀ p : S) (Γ : S→Matrix (Fin 3) (Fin 3) ℝ)
    {s : ℝ} (hs : 0<s) {A : Matrix (Fin 3) (Fin 3) ℝ} (h : ∀i j,|A i j-Γ p i j|≤s) :
    ∀i j,|Γ (selectShape p₀ Γ s (shapeCode s A)) i j-Γ p i j|≤4*s := by
  let z := shapeCode s A
  have hp : gridFit Γ s z p := by
    intro i j
    have H := rounded_entry hs A i j
    have H' := abs_sub_le (Γ p i j) (A i j) (s*(z i j:ℤ))
    rw [abs_sub_comm (Γ p i j) (A i j)] at H'
    exact H'.trans (by linarith only [h i j,H])
  have hex : ∃t,gridFit Γ s z t := ⟨p,hp⟩
  have hsel : gridFit Γ s z (selectShape p₀ Γ s z) := by
    rw [selectShape,dite_eq_left hex]
    exact hex.choose_spec
  intro i j
  have H := abs_sub_le (Γ (selectShape p₀ Γ s z) i j) (s*(z i j:ℤ)) (Γ p i j)
  rw [abs_sub_comm (s*(z i j:ℤ)) (Γ p i j)] at H
  exact H.trans (by linarith only [hsel i j,hp i j])

/-- The good-code event controls the selected member of the asserted
covariance family for every subsequent use, including arbitrary functions
or Markov rules preassigned to its countable labels. -/
theorem grid_probability {Ω S : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p₀ p : S) (Γ : S→Matrix (Fin 3) (Fin 3) ℝ) (F : Ω→Matrix (Fin 3) (Fin 3) ℝ)
    {s : ℝ} (hs : 0<s) {δ : ℝ≥0∞}
    (h : P {x | ∃i j,s < |F x i j-Γ p i j|}≤δ) :
    P {x | ∃i j,4*s < |Γ (selectShape p₀ Γ s (shapeCode s (F x))) i j-Γ p i j|}≤δ := by
  apply (measure_mono _).trans h
  rintro x ⟨i,j,hij⟩
  by_contra hn
  have H (a b) : |F x a b-Γ p a b|≤s := le_of_not_gt (fun h => hn ⟨a,b,h⟩)
  exact hij.not_ge (selected_error p₀ p Γ hs H i j)

end
end ConfidenceBalls.Raw
