module

public import ConfidenceBalls.MultiWishart

/-! Gaussian likelihood ratios for independent rows with different means.
A change of row covariance and a deterministic shift need not share axes. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

def shiftedRow (G : Matrix ι ι ℝ) (m : ι → ℝ) := (row G).map (fun x => m+x)

instance (G : Matrix ι ι ℝ) (m : ι → ℝ) : IsProbabilityMeasure (shiftedRow G m) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

theorem shifted_density {G : Matrix ι ι ℝ} (hG : G.PosDef) (m : ι → ℝ) :
    shiftedRow G m=(volume : Measure (ι → ℝ)).withDensity (fun x=>ENNReal.ofReal (density G (x-m))) := by
  let v : Measure (ι → ℝ) := volume
  have inv : v.map (fun x => m+x)=v := (measurePreserving_add_left v m).map_eq
  ext s hs
  rw [shiftedRow,Measure.map_apply (by fun_prop) hs,row_density hG,withDensity_apply _ ((by fun_prop : Measurable (m+·)) hs),
    withDensity_apply _ hs]
  change _=∫⁻ x in s, ENNReal.ofReal (density G (x-m)) ∂v
  conv_rhs => rw [← inv,setLIntegral_map hs (by fun_prop) (by fun_prop)]
  simp [v]

def shiftedScore (G T : Matrix ι ι ℝ) (m b x : ι → ℝ) :=
  (log G.det-log T.det+Gram.loss G⁻¹ (x-m)-Gram.loss T⁻¹ (x-b))/2

@[fun_prop] theorem measurable_shiftedScore (G T : Matrix ι ι ℝ) (m b : ι → ℝ) :
    Measurable (shiftedScore G T m b) := by
  unfold shiftedScore Gram.loss mulVec dotProduct
  fun_prop

theorem shifted_change {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) (m b : ι → ℝ) :
    (shiftedRow G m).withDensity (fun x=>ENNReal.ofReal (exp (shiftedScore G T m b x)))=shiftedRow T b := by
  rw [shifted_density hG,shifted_density hT,← withDensity_mul _ (by fun_prop) (by fun_prop)]
  apply withDensity_congr_ae
  filter_upwards with x
  change ENNReal.ofReal (density G (x-m))*ENNReal.ofReal (exp (shiftedScore G T m b x))=ENNReal.ofReal (density T (x-b))
  rw [← ENNReal.ofReal_mul (show 0≤density G (x-m) from (exp_pos _).le)]
  unfold density shiftedScore
  rw [← exp_add]
  congr 2
  ring

def shiftedRows (G : Matrix ι ι ℝ) (M : Matrix ρ ι ℝ) := Measure.pi (fun i => shiftedRow G (M i))

instance (G : Matrix ι ι ℝ) (M : Matrix ρ ι ℝ) : IsProbabilityMeasure (shiftedRows G M) := by
  let _ (i : ρ) : IsProbabilityMeasure (shiftedRow G (M i)) := inferInstance
  unfold shiftedRows
  infer_instance

theorem sum_change {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) (M B : Matrix ρ ι ℝ) :
    (shiftedRows G M).withDensity (fun X=>ENNReal.ofReal (exp (∑j,shiftedScore G T (M j) (B j) (X j)))) =
      shiftedRows T B := by
  let _ (i : ρ) : IsProbabilityMeasure (shiftedRow T (B i)) := inferInstance
  let _ (i : ρ) : IsProbabilityMeasure (shiftedRow G (M i)) := inferInstance
  let μ j := shiftedRow G (M j)
  let ν j := shiftedRow T (B j)
  let w (j : ρ) (x : ι → ℝ) := exp (shiftedScore G T (M j) (B j) x)
  have he j : (μ j).withDensity (fun x=>ENNReal.ofReal (w j x))=ν j := shifted_change hG hT _ _
  have mw j : Measurable (w j) := by dsimp [w]; fun_prop
  have hw j : ∫⁻x,ENNReal.ofReal (w j x) ∂μ j ≠ ⊤ := by
    have hh := measure_ne_top (ν j) univ
    rwa [← he,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hh
  have hi j := (lintegral_ofReal_ne_top_iff_integrable (mw j).aestronglyMeasurable
    (ae_of_all (μ j) (fun x => (exp_pos (shiftedScore G T (M j) (B j) x)).le))).mp (hw j)
  have hn j (s : Set (ι → ℝ)) (hs : MeasurableSet s) : ν j s=ENNReal.ofReal (∫ x in s,w j x ∂μ j) := by
    rw [← he,withDensity_apply _ hs,ofReal_integral_eq_lintegral_ofReal (hi j).restrict
      (ae_of_all _ fun _ => (exp_pos _).le)]
  symm
  apply Measure.pi_eq
  intro s hs
  simp only [shiftedRows,exp_sum,withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi]
  have hip : Integrable (fun z : ρ → ι → ℝ=>∏ i,w i (z i)) (Measure.pi fun i => (μ i).restrict (s i)) :=
    Integrable.fintype_prod (fun j => (hi j).restrict)
  change (∫⁻ z : ρ → ι → ℝ, ENNReal.ofReal (∏ i,w i (z i)) ∂Measure.pi (fun i => (μ i).restrict (s i)))=∏ j,ν j (s j)
  rw [← ofReal_integral_eq_lintegral_ofReal hip (ae_of_all _ fun z=>Finset.prod_nonneg (fun _ _=>(exp_pos _).le)),
    integral_fintype_prod_eq_prod]
  simp_rw [hn _ _ (hs _)]
  exact ENNReal.ofReal_prod_of_nonneg fun _ _=>integral_nonneg (fun _ => (exp_pos _).le)

theorem shift_decomposition {G T : Matrix ι ι ℝ} (hG : G.PosDef) (m b z : ι → ℝ) :
    shiftedScore G T m b (b+z)=rowScore G T z+
      Gram.loss G⁻¹ (b-m)/2+ z ⬝ᵥ G⁻¹ *ᵥ (b-m) := by
  have hsym := Gram.symm_pair hG.inv.isHermitian.isSymm (b-m) z
  have he : b+z-m=(b-m)+z := by abel
  rw [shiftedScore,rowScore,he,add_sub_cancel_left]
  simp only [Gram.loss,Matrix.mulVec_add,Matrix.sub_mulVec,add_dotProduct,dotProduct_add,dotProduct_sub]
  linarith

theorem sum_decomposition [Nonempty ρ] {G T : Matrix ι ι ℝ} (hG : G.PosDef) (M B Z : Matrix ρ ι ℝ) :
    (∑ j,shiftedScore G T (M j) (B j) (B j+Z j)) =
      (Fintype.card ρ:ℝ)*score G T (empirical Z)+(∑ j,Gram.loss G⁻¹ (B j-M j))/2+
        ∑ j,Z j ⬝ᵥ G⁻¹ *ᵥ (B j-M j) := by
  simp_rw [shift_decomposition hG,Finset.sum_add_distrib,Finset.sum_div,score_sum G T Z]

end
end ConfidenceBalls.MultiGaussian
