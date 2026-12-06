module

public import ConfidenceBalls.LabelReflection
public import ConfidenceBalls.Studies
public import ConfidenceBalls.TraceGaussianModel

/-! The weighted separation of several conditional Gaussian means equals
the Schur complement of their mixed Gram at a common diagnostic. -/

@[expose] public section

namespace ConfidenceBalls.LabelReflection

open MeasureTheory ProbabilityTheory Matrix Set TraceGaussian

noncomputable section

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq κ]

def pooledWeight (p : ι → ℝ) (w : ι → κ → ℝ) : κ → ℝ := ∑ j,p j • w j

def separation (H : Matrix κ κ ℝ) (p a : ι → ℝ) (w : ι → κ → ℝ) :=
  (∑ j,p j*(Gram.loss H (w j)+a j))-Gram.loss H (pooledWeight p w)

omit [DecidableEq κ] in
theorem continuous_separation (p a : ι → ℝ) (w : ι → κ → ℝ) :
    Continuous (fun H => separation H p a w) := by
  unfold separation Gram.loss Matrix.mulVec dotProduct
  fun_prop

theorem separation_at_gram {H : Matrix κ κ ℝ} (hH : H.PosDef) (P : ι → Fiber.Point κ) (p : ι → ℝ) :
    separation H p (fun j => Fiber.value H (P j)) (fun j => H⁻¹ *ᵥ (P j).2) =
      Fiber.value H (∑ j,p j • P j) := by
  have he (v : κ → ℝ) : Gram.loss H (H⁻¹ *ᵥ v) = Gram.loss H⁻¹ v := by
    rw [Gram.loss,Gram.loss,Gram.solve hH,dotProduct_comm]
  have hw : pooledWeight p (fun j => H⁻¹ *ᵥ (P j).2)=H⁻¹ *ᵥ (∑ j,p j • (P j).2) := by
    simp [pooledWeight,Matrix.mulVec_sum,Matrix.mulVec_smul]
  simp only [separation,hw,he,Fiber.value,add_sub_cancel,
    Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
def displacement (D : Matrix ρ κ ℝ) (w : κ → ℝ) : E ρ := WithLp.toLp 2 (D *ᵥ w)

omit [DecidableEq κ] in
theorem displacement_norm (D : Matrix ρ κ ℝ) (w : κ → ℝ) :
    ‖displacement D w‖^2 = Gram.loss (Studies.diagGram D) w := by
  rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  exact (D.dotProduct_transpose_mulVec w (D *ᵥ w)).symm.trans (by simp [Gram.loss,Studies.diagGram,Matrix.mulVec_mulVec])

omit [DecidableEq κ] in
theorem weighted_displacement (D : Matrix ρ κ ℝ) (p : ι → ℝ) (w : ι → κ → ℝ) :
    ∑ j,p j • displacement D (w j) = displacement D (pooledWeight p w) := by
  ext i
  simp [displacement,pooledWeight,Matrix.mulVec_sum,Matrix.mulVec_smul]

omit [DecidableEq κ] in
/-- At every finite row count, the probability of observing a large
mixed loss is bounded by the common width error, the residual lower
tails and the coverage failures under the individual regressions. -/
theorem gram_converse (q : Measure (Matrix ρ κ ℝ)) [IsProbabilityMeasure q]
    (Q : ι → Measure (E ρ)) [∀ j, IsProbabilityMeasure (Q j)]
    (hs : ∀ j, MeasurePreserving (fun z : E ρ => -z) (Q j) (Q j))
    (p a : ι → ℝ) (hp : ∀ j, 0≤p j) (h1 : ∑ j,p j=1) (w : ι → κ → ℝ)
    (k : Experiment.Rule (Matrix ρ κ ℝ) (E ρ)) [IsMarkovKernel k] {r : ℝ} (hr : 0≤r) :
    q {D | r^2<separation (Studies.diagGram D) p a w} ≤
      (∫⁻ D, TraceExperiment.wideAt k (ENNReal.ofReal r) D ∂q)+
      ∑ j, ((Q j) {g | ‖g‖^2<a j}+2*∫⁻ D, ∫⁻ g,
        k D (Experiment.failure (-(displacement D (w j)+g)) ⊤) ∂Q j ∂q) := by
  have hh := common_diagnostic q Q hs (fun j D => displacement D (w j))
    (fun j => by unfold displacement Matrix.mulVec dotProduct; fun_prop) a p hp h1 k hr
  simpa only [weighted_displacement,displacement_norm,separation] using hh

end
end ConfidenceBalls.LabelReflection
