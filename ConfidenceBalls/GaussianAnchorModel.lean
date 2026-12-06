module

public import ConfidenceBalls.GaussianAnchorRegression
public import ConfidenceBalls.ReliabilityOffset

/-! Gaussian observations in anchor and difference coordinates. An arbitrary
ball in the observed experiment yields one offset rule valid on every
allowed reliability face. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory TraceGaussian TraceExperiment
open scoped ENNReal Topology

noncomputable section

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq ι] [DecidableEq κ]

theorem observed_marginal {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (M : ρ→ι→ℝ) (f : κ→ι) :
    MeasurePreserving (columns (ρ := ρ) f) (observed G M)
      (observed (G.submatrix f f) (columns f M)) := by
  have hp := (shift_rows (G.submatrix f f) (columns f M)).comp (marginal_rows (ρ := ρ) hG f)
  refine ⟨by unfold columns;fun_prop,?_⟩
  rw [← (shift_rows G M).map_eq,Measure.map_map (by unfold columns;fun_prop) (by fun_prop),← hp.map_eq]
  rfl

def anchorData (X : ρ → (Unit ⊕ κ) → ℝ) : E ρ × Matrix ρ κ ℝ :=
  (WithLp.toLp 2 (fun r => X r (.inl ())), Matrix.of (columns Sum.inr X))

omit [Fintype κ] [DecidableEq κ] in
@[fun_prop] theorem measurable_anchorData : Measurable (anchorData (κ := κ) (ρ := ρ)) := by
  apply Measurable.prodMk
  · exact (show Measurable (WithLp.toLp 2 : (ρ → ℝ) → E ρ) by fun_prop).comp (by fun_prop)
  · unfold columns
    apply Measurable.of_eval; intro r; apply Measurable.of_eval; intro j; fun_prop

def anchorMean (θ : E ρ) (M : Matrix ρ κ ℝ) (r : ρ) : Unit ⊕ κ → ℝ := Sum.elim (fun _ => θ r) (M r)

def anchorLaw (G : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ) (θ : E ρ) (M : Matrix ρ κ ℝ) :=
  (observed G (anchorMean θ M)).map anchorData

instance (G : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ) (θ : E ρ) (M : Matrix ρ κ ℝ) :
    IsProbabilityMeasure (anchorLaw G θ M) := by
  unfold anchorLaw
  infer_instance

def residualData (X : ρ → Unit → ℝ) : E ρ := WithLp.toLp 2 (fun r => X r ())

omit [Fintype κ] [DecidableEq κ] in
@[fun_prop] theorem measurable_residualData : Measurable (residualData (ρ := ρ)) := by
  unfold residualData
  fun_prop

theorem anchor_marginal {G : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ} (hG : G.PosSemidef)
    (M : Matrix ρ κ ℝ) : (anchorLaw G 0 M).map Prod.fst=
      (observed (G.submatrix Sum.inl Sum.inl) (0 : ρ → Unit → ℝ)).map residualData := by
  have h := observed_marginal hG (anchorMean 0 M) (Sum.inl : Unit → Unit ⊕ κ)
  have he : columns Sum.inl (anchorMean (0:E ρ) M)=0 := rfl
  rw [he] at h
  rw [anchorLaw,Measure.map_map measurable_fst measurable_anchorData,← h.map_eq,
    Measure.map_map measurable_residualData h.measurable]
  rfl

theorem diagnostic_marginal {G : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ} (hG : G.PosSemidef)
    (M : Matrix ρ κ ℝ) : (anchorLaw G 0 M).map Prod.snd=observed (G.submatrix Sum.inr Sum.inr) M := by
  rw [anchorLaw,Measure.map_map measurable_snd measurable_anchorData]
  exact (observed_marginal hG (anchorMean (0 : E ρ) M) (Sum.inr : κ→Unit ⊕ κ)).map_eq

theorem anchor_translate (G : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ) (θ : E ρ) (M : Matrix ρ κ ℝ) :
    (anchorLaw G 0 M).map (shifted θ)=anchorLaw G θ M := by
  rw [anchorLaw,anchorLaw,Measure.map_map (by unfold shifted;fun_prop) measurable_anchorData,
    ← (shift_rows G (anchorMean (0 : E ρ) M)).map_eq,← (shift_rows G (anchorMean θ M)).map_eq,
    Measure.map_map ((by unfold shifted;fun_prop : Measurable (shifted (F := Matrix ρ κ ℝ) θ)).comp measurable_anchorData) (by fun_prop),
    Measure.map_map measurable_anchorData (by fun_prop)]
  congr 1
  funext X
  apply Prod.ext
  · ext r
    change θ r+(0+X r (.inl ()))=θ r+X r (.inl ())
    simp
  · rfl

end
end ConfidenceBalls.MultiGaussian
