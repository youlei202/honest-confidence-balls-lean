module

public import ConfidenceBalls.ContactWindowRoot
public import ConfidenceBalls.ContactWindowLowerBox

/-! The shared Gaussian observation and the four local bounds required
by the converse in the positive logarithmic window. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

def windowGram (v r : ℝ) (D : DiagnosticMatrix) (i j : Fin 2) := r • point (v/r) D i j
def windowCov (v r : ℝ) (D : DiagnosticMatrix) (i j : Fin 2) := v⁻¹ • windowGram v r D i j

def WindowBoxes (d : ℕ→ℕ) (L b : ℕ→ℝ) (D : DiagnosticMatrix) (i j : Fin 2) : Prop :=
  ∃ (C:ℝ) (P : (n:ℕ)→Set (Fin (d n)→Fin 2→ℝ)), 1≤C ∧ ∀ᶠ n in atTop,
    let v:=(d n:ℝ)/L n
    let r:=testingExponent v D i j (b n)
    let H:=windowGram v r D i j
    let Q:=rows (Fin (d n)) (windowCov v r D i j)
    let A:=nominalMatrix (v/r) D i j
    MeasurableSet (P n) ∧ (C*√(L n))⁻¹≤Q.real (P n) ∧
      (∀X∈P n, |(A*(scaledGram (L n) X-H)).trace|≤C/L n ∧ ∀u w, |scaledGram (L n) X u w-H u w|≤C/√(L n)) ∧
      ∀ (f : (Fin (d n)→Fin 2→ℝ)→ℝ≥0∞), Measurable f → (∀X,f X≤1) → ∀δ : ℝ≥0∞,
        (∀u:Fin (d n)→ℝ,GaussianNorm.normSq u=L n*b n → (∫⁻X,f X ∂observed D (rankMeans u (registry i)))≤δ) →
        (∫⁻X in P n,f X ∂Q)≤SingleLower.ee (r*L n+C)*δ

theorem WindowBoxes.comp {d : ℕ→ℕ} {L b : ℕ→ℝ} {D : DiagnosticMatrix} {i j : Fin 2}
    (h : WindowBoxes d L b D i j) {s : ℕ→ℕ} (hs : Tendsto s atTop atTop) :
    WindowBoxes (d ∘ s) (L ∘ s) (b ∘ s) D i j := by
  obtain ⟨C,P,hC,hh⟩:=h
  exact ⟨C,fun n=>P (s n),hC,hs.eventually hh⟩

end
end ConfidenceBalls.Contact
