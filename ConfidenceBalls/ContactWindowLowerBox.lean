module

public import ConfidenceBalls.ContactWindowPriorOpt
public import ConfidenceBalls.GaussianCommonSeparation
public import Mathlib.Probability.ConditionalProbability

/-! The finite-sample converse conditioned on a shared diagnostic box.
A Gaussian prior supported on a single free column preserves honesty. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection TraceExperiment
open scoped ENNReal ProbabilityTheory Topology

noncomputable section

variable {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [Fintype κ] [DecidableEq ι] [DecidableEq ρ] [DecidableEq κ]

theorem supported_prior_test {G : Matrix ι ι ℝ} (hG : G.PosSemidef) {q : ℝ} (hq : 0≤q)
    (e : ι→ℝ) (f : (ρ→ι→ℝ)→ℝ≥0∞) (hf : Measurable f) {δ : ℝ≥0∞}
    (h : ∀u : ρ→ℝ,(∫⁻X,f X ∂observed G (rankMeans u e))≤δ) :
    (∫⁻X,f X ∂rows ρ (G+spike q e))≤δ := by
  let Y:=factorAt () q e
  have he (Z : ρ→Unit→ℝ) : color Yᵀ Z=rankMeans (fun r=>√q*Z r ()) e := by
    funext r j
    simp [color,Matrix.mulVec,dotProduct,Y,factorAt,rankMeans,smul_eq_mul]
    ring
  rw [add_comm,←factorAt_gram () hq e,test_mixture _ hG f hf]
  apply LE.le.trans_eq (lintegral_mono fun Z=>?_ ) (show (∫⁻_ : ρ→Unit→ℝ,δ ∂rows ρ 1)=δ by simp)
  change (∫⁻X,f X ∂shiftedRows G (color Yᵀ Z))≤δ
  rw [he,shiftedRows_eq_observed]
  exact h _

def conditionalMiss (k : Experiment.Rule (Matrix ρ κ ℝ) (E ρ)) (V : Matrix Unit Unit ℝ)
    (w : κ→ℝ) (D : Matrix ρ κ ℝ) :=
  ∫⁻ g,k D (Experiment.failure (-(displacement D w+g)) ⊤) ∂residualLaw ρ V

omit [DecidableEq ρ] [DecidableEq κ] in
@[fun_prop] theorem measurable_conditionalMiss (k : Experiment.Rule (Matrix ρ κ ℝ) (E ρ)) [IsMarkovKernel k] (V : Matrix Unit Unit ℝ) (w : κ→ℝ) :
    Measurable (conditionalMiss k V w) := by
  unfold conditionalMiss
  apply Measurable.lintegral_prod_right' (f:=fun z : Matrix ρ κ ℝ×E ρ=>k z.1 (Experiment.failure (-(displacement z.1 w+z.2)) ⊤))
  exact (measurable_failAt k ⊤).comp (show Measurable (fun z : Matrix ρ κ ℝ×E ρ=>(displacement z.1 w+z.2,z.1)) by
    unfold displacement Matrix.mulVec dotProduct;fun_prop)

omit [DecidableEq ρ] [DecidableEq κ] in
theorem conditionalMiss_le_one (k : Experiment.Rule (Matrix ρ κ ℝ) (E ρ)) [IsMarkovKernel k]
    (V : Matrix Unit Unit ℝ) (w : κ→ℝ) (D : Matrix ρ κ ℝ) : conditionalMiss k V w D≤1 := by
  exact (lintegral_mono fun _=>prob_le_one).trans_eq (by simp)

omit [DecidableEq ρ] in
theorem conditionalMiss_integral (k : Experiment.Rule (Matrix ρ κ ℝ) (E ρ)) [IsMarkovKernel k]
    {V : Matrix Unit Unit ℝ} {H : Matrix κ κ ℝ} (hV : V.PosSemidef) (hH : H.PosSemidef) (w : κ→ℝ) :
    (∫⁻D,conditionalMiss k V w D ∂rows ρ H)=∫⁻X,failAt k ⊤ (anchorData X) ∂rows ρ (regressionCov V H (regressionWeight w)) :=
  regression_miss hV hH w k

omit [DecidableEq ι] [DecidableEq ρ] [DecidableEq κ] in
theorem box_reflection (Q : Measure (Matrix ρ κ ℝ)) [IsProbabilityMeasure Q] {P : Set (Matrix ρ κ ℝ)}
    (hpos : Q P≠0) (p a : ι→ℝ) (hp : ∀j,0≤p j) (hs : ∑j,p j=1)
    (V : ι→Matrix Unit Unit ℝ) (hV : ∀j,(V j).PosSemidef) (w : ι→κ→ℝ)
    (k : Experiment.Rule (Matrix ρ κ ℝ) (E ρ)) [IsMarkovKernel k] {r : ℝ} (hr : 0≤r)
    (hgap : ∀D∈P,r^2<separation (Studies.diagGram D) p a w) :
    1≤(Q P)⁻¹*(∫⁻D in P,wideAt k (ENNReal.ofReal r) D ∂Q)+
      ∑j,((residualLaw ρ (V j)) {g | ‖g‖^2<a j}+2*((Q P)⁻¹*(∫⁻D in P,conditionalMiss k (V j) (w j) D ∂Q))) := by
  let _ := cond_isProbabilityMeasure (μ:=Q) hpos
  have hh:=gram_converse Q[|P] (fun j=>residualLaw ρ (V j)) (fun j=>residual_symmetric (hV j)) p a hp hs w k hr
  have hleft : 1≤Q[|P] {D | r^2<separation (Studies.diagGram D) p a w}:=by
    rw [←cond_apply_self hpos (measure_ne_top Q P)]
    exact measure_mono hgap
  apply (hleft.trans hh).trans_eq
  simp only [ProbabilityTheory.cond,lintegral_smul_measure,smul_eq_mul,conditionalMiss]

end
end ConfidenceBalls.Contact
