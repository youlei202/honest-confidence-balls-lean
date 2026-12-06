module

public import ConfidenceBalls.MultiGaussianDensity

/-! Exact change of measure for the Gram of independent Gaussian rows,
with determinants and traces in the original coordinates. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

def rows (ρ : Type*) [Fintype ρ] (G : Matrix ι ι ℝ) : Measure (ρ → ι → ℝ) :=
  Measure.pi (fun _ : ρ => row G)

instance (G : Matrix ι ι ℝ) : IsProbabilityMeasure (rows ρ G) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

def scatter (X : ρ → ι → ℝ) : Matrix ι ι ℝ := ∑ r, vecMulVec (X r) (X r)

def empirical (X : ρ → ι → ℝ) : Matrix ι ι ℝ := (Fintype.card ρ : ℝ)⁻¹ • scatter X

def score (G T H : Matrix ι ι ℝ) :=
  (log G.det-log T.det-((T⁻¹-G⁻¹)*H).trace)/2

def divergence (G T : Matrix ι ι ℝ) :=
  ((G⁻¹*T).trace-(Fintype.card ι : ℝ)-log T.det+log G.det)/2

def rowScore (G T : Matrix ι ι ℝ) (x : ι → ℝ) :=
  (log G.det-log T.det-Gram.loss (T⁻¹-G⁻¹) x)/2

@[fun_prop] private theorem measurable_rowScore (G T : Matrix ι ι ℝ) : Measurable (rowScore G T) := by
  unfold rowScore Gram.loss mulVec dotProduct;fun_prop

theorem row_change {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) :
    (row G).withDensity (fun x => ENNReal.ofReal (exp (rowScore G T x)))=row T := by
  rw [row_density hG,row_density hT,← withDensity_mul _ (by fun_prop) (by fun_prop)]
  apply withDensity_congr_ae
  filter_upwards [] with x
  change ENNReal.ofReal (density G x)*ENNReal.ofReal (exp (rowScore G T x))=ENNReal.ofReal (density T x)
  rw [density,density,← ENNReal.ofReal_mul (exp_nonneg _),← exp_add]
  congr 2
  simp only [rowScore,Gram.loss,sub_mulVec,dotProduct_sub]
  ring

private theorem product_change {Z : Type*} [MeasurableSpace Z] (μ ν : Measure Z) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (w : Z → ℝ) (mw : Measurable w) (wn : ∀z,0≤w z)
    (he : μ.withDensity (fun z=>ENNReal.ofReal (w z))=ν) :
    (Measure.pi (fun _ : ρ=>μ)).withDensity (fun z=>ENNReal.ofReal (∏ i,w (z i)))=Measure.pi (fun _ : ρ=>ν) := by
  have hw' : ∫⁻ z, ENNReal.ofReal (w z) ∂μ ≠ ⊤ := by
    have hm := measure_ne_top ν univ
    rwa [← he,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hm
  have hi := (lintegral_ofReal_ne_top_iff_integrable mw.aestronglyMeasurable (ae_of_all _ wn)).mp hw'
  have hn (s : Set Z) (hs : MeasurableSet s) : ν s=ENNReal.ofReal (∫ z in s,w z ∂μ) := by
    rw [← he,withDensity_apply _ hs,ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ wn)]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi]
  have hip : Integrable (fun z : ρ → Z=>∏ i,w (z i)) (Measure.pi fun i => μ.restrict (s i)) :=
    Integrable.fintype_prod (fun _ => hi.restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hip (ae_of_all _ fun z=>Finset.prod_nonneg (fun _ _=>wn _)),
    integral_fintype_prod_eq_prod]
  simp_rw [hn _ (hs _)]
  exact ENNReal.ofReal_prod_of_nonneg fun _ _=>integral_nonneg wn

omit [Fintype ι] [DecidableEq ι] in
theorem scatter_entry (X : ρ → ι → ℝ) (i j : ι) :
    scatter X i j=∑ r, X r i*X r j := by simp [scatter,Matrix.sum_apply,vecMulVec_apply]

omit [DecidableEq ι] in
theorem trace_scatter (A : Matrix ι ι ℝ) (X : ρ → ι → ℝ) :
    (A*scatter X).trace=∑ r, Gram.loss A (X r) := by
  rw [scatter,Finset.mul_sum,Matrix.trace_sum]
  exact Finset.sum_congr rfl fun r _=>by rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]; rfl

theorem score_sum [Nonempty ρ] (G T : Matrix ι ι ℝ) (X : ρ → ι → ℝ) :
    ∑ r,rowScore G T (X r)=(Fintype.card ρ : ℝ)*score G T (empirical X) := by
  have hd : (Fintype.card ρ : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  unfold rowScore score empirical
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,trace_scatter]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

/-- This density ratio is valid for the entire sample and therefore for
any randomized statistic of those observations. No Wishart Jacobian is
needed. The Gaussian base and tilted covariances need not commute. -/
theorem wishart_tilt [Nonempty ρ] {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) :
    (rows ρ G).withDensity
      (fun X=>ENNReal.ofReal (exp ((Fintype.card ρ : ℝ)*score G T (empirical X))))=rows ρ T := by
  have hp := product_change (ρ := ρ) (row G) (row T) (fun x=>exp (rowScore G T x))
    (measurable_rowScore _ _).exp (fun _=>exp_nonneg _) (row_change hG hT)
  have he (X : ρ → ι → ℝ) : (∏ r,exp (rowScore G T (X r)))=exp ((Fintype.card ρ : ℝ)*score G T (empirical X)) := by
    rw [← exp_sum,score_sum]
  simpa only [rows,he] using hp

theorem score_at_target {G T : Matrix ι ι ℝ} (hT : T.PosDef) :
    score T G T = -divergence G T := by
  rw [score,divergence,Matrix.sub_mul,Matrix.trace_sub,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT.det_pos.ne'),Matrix.trace_one]
  ring

end
end ConfidenceBalls.MultiGaussian
