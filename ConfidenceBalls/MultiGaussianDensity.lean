module

public import ConfidenceBalls.TraceGaussianModel
public import ConfidenceBalls.TraceQuantileDensity
public import ConfidenceBalls.GaussianPower
public import ConfidenceBalls.Gram
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Lebesgue density for Gaussian rows in ordinary matrix coordinates.
All covariance comparisons below concern the original observations. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix TraceGaussian TraceQuantile MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Matrix MatrixOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def row (G : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian (0 : E ι) G).map WithLp.ofLp

instance (G : Matrix ι ι ℝ) : IsProbabilityMeasure (row G) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

def density (G : Matrix ι ι ℝ) (x : ι → ℝ) :=
  exp (-((Fintype.card ι : ℝ)*log (2*π)+log G.det+Gram.loss G⁻¹ x)/2)

@[fun_prop] theorem measurable_density (G : Matrix ι ι ℝ) : Measurable (density G) := by
  unfold density Gram.loss Matrix.mulVec dotProduct
  fun_prop

theorem row_linear (A : Matrix ι ι ℝ) :
    MeasurePreserving (fun x : ι → ℝ => A *ᵥ x) (GaussianNorm.law 0) (row (A*Aᵀ)) := by
  have h0 : MeasurePreserving (WithLp.toLp 2) (GaussianNorm.law (0 : ι → ℝ)) (multivariateGaussian 0 (1:Matrix ι ι ℝ)) := by
    rw [multivariateGaussian_zero_one]; exact ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have h := (unit_linear_image A (0:E ι)).comp h0
  rw [map_zero] at h
  exact (show MeasurePreserving WithLp.ofLp (multivariateGaussian (0:E ι) (A*Aᵀ)) (row (A*Aᵀ)) from
    ⟨by fun_prop,rfl⟩).comp h

omit [DecidableEq ι] in
private theorem standard_density (z : ι → ℝ) :
    diagDensity 0 1 z=exp (-((Fintype.card ι:ℝ)*log (2*π)+∑ i, (z i)^2)/2) := by
  have h (w : ℝ) : gaussianPDFReal 0 1 w=exp (-(log (2*π)+(w)^2)/2) := by
    have hc : exp (-log (2*π)/2)=(√(2*π))⁻¹ := by
      rw [neg_div,← log_sqrt (by positivity),exp_neg,exp_log (by positivity)]
    rw [show -(log (2*π)+w^2)/2 = -log (2*π)/2+(-w^2/2) by ring,exp_add,hc]
    simp [gaussianPDFReal,neg_div]
  unfold diagDensity
  simp only [Pi.zero_apply,Pi.one_apply,h,← exp_sum]
  congr 1
  simp_rw [neg_add,add_div]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_div,Finset.sum_neg_distrib]
  ring

private theorem density_factor (A : Matrix ι ι ℝ) (hA : A.det≠0) (x : ι → ℝ) :
    |A.det⁻¹| * diagDensity 0 1 (A⁻¹ *ᵥ x)=density (A*Aᵀ) x := by
  have hq : Gram.loss (A*Aᵀ)⁻¹ x = ∑ i, (A⁻¹ *ᵥ x) i^2 := by
    rw [Gram.loss,Matrix.mul_inv_rev,← transpose_nonsing_inv,← mulVec_mulVec,dotProduct_transpose_mulVec]
    simp [dotProduct,pow_two]
  have hd : log ((A*Aᵀ).det)=2*log |A.det| := by
    rw [det_mul,det_transpose,log_mul hA hA,log_abs]; ring
  have hj : |A.det⁻¹| = exp (-log |A.det|) := by
    rw [abs_inv,exp_neg,exp_log (abs_pos.mpr hA)]
  rw [standard_density,hj,← exp_add,density,hq,hd]
  congr 1
  ring

private theorem factor_of_posDef {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    ∃ A : Matrix ι ι ℝ, A.det≠0 ∧ A*Aᵀ=G := by
  let A := CFC.sqrt G
  have hA : A.PosSemidef := (CFC.sqrt_nonneg G).posSemidef
  have ht : Aᵀ=A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have he : A*Aᵀ=G := by rw [ht,← sq]; exact CFC.sq_sqrt G hG.posSemidef.nonneg
  refine ⟨A,?_,he⟩
  have hdet := congrArg Matrix.det he
  rw [det_mul,det_transpose] at hdet
  exact fun hz => hG.det_pos.ne' (by simp [hz] at hdet;exact hdet.symm)

theorem row_density {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    row G = (volume : Measure (ι → ℝ)).withDensity (fun x=>ENNReal.ofReal (density G x)) := by
  obtain ⟨A,hA,rfl⟩ := factor_of_posDef hG
  let f (z : ι → ℝ) := A *ᵥ z
  let g (z : ι → ℝ) := A⁻¹ *ᵥ z
  have mf : Measurable f := by dsimp [f,Matrix.mulVec,dotProduct];fun_prop
  have mg : Measurable g := by dsimp [g,Matrix.mulVec,dotProduct];fun_prop
  have hgf (z : ι → ℝ) : g (f z)=z := by
    dsimp [g,f];rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),one_mulVec]
  have hc : (volume : Measure (ι→ℝ)).map f=ENNReal.ofReal |A.det⁻¹| • volume :=
    Real.map_matrix_volume_pi_eq_smul_volume_pi hA
  have hstd : GaussianNorm.law (0 : ι → ℝ)=(volume : Measure (ι→ℝ)).withDensity
      (fun z=>ENNReal.ofReal (diagDensity 0 1 z)) := (diag_density _ (fun _=>one_ne_zero)).symm
  ext s hs
  rw [← (row_linear A).map_eq,Measure.map_apply mf hs,hstd,
    MeasureTheory.withDensity_apply _ (mf hs),MeasureTheory.withDensity_apply _ hs]
  let w (z : ι → ℝ) := ENNReal.ofReal (diagDensity 0 1 (g z))
  have mw : Measurable w := (measurable_diagDensity _ _).ennreal_ofReal.comp mg
  have he : ∫⁻ z in s, w z ∂(volume.map f) = ∫⁻ z in f ⁻¹' s, ENNReal.ofReal (diagDensity 0 1 z) := by
    rw [setLIntegral_map hs mw mf]
    apply lintegral_congr
    intro z; dsimp [w]; rw [hgf]
  rw [← he,hc,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,← lintegral_const_mul _ mw]
  apply lintegral_congr
  intro z
  exact (ENNReal.ofReal_mul (abs_nonneg _)).symm.trans (congrArg ENNReal.ofReal (density_factor A hA z))

end
end ConfidenceBalls.MultiGaussian
