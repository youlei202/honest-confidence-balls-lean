module

public import ConfidenceBalls.RawAffine
public import ConfidenceBalls.TracePriorDensity

/-! Uniform comparison of close Gaussian covariance shapes. Coordinate
variances below an isotropic envelope are first dominated on the whole
space, after which only a scalar inflation remains. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set Matrix TraceQuantile TraceGaussian
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

theorem diagonal_scale {d : ℕ} (a v : Fin d→ℝ≥0) :
    MeasurePreserving (fun z : Fin d→ℝ => fun i => √(a i:ℝ)*z i) (diagLaw 0 v) (diagLaw 0 (a*v)) := by
  refine measurePreserving_pi _ _ (f := fun i z => √(a i:ℝ)*z) ?_
  intro i
  refine ⟨by fun_prop,?_⟩
  rw [gaussianReal_map_const_mul]
  simp

theorem diagonal_inflation {d : ℕ} (v : Fin d→ℝ≥0) {ε : ℝ} (hε : 0≤ε) (hε' : ε≤1/2)
    (hl : ∀i,1-ε≤(v i:ℝ)) (hu : ∀i,(v i:ℝ)≤1+ε) (f : (Fin d→ℝ)→ℝ≥0∞) (hf : Measurable f) :
    ∫⁻x, f x ∂diagLaw 0 v≤ENNReal.ofReal (exp (2*d*ε))*∫⁻x,f x ∂diagLaw 0 (fun _ => ⟨1+ε,by positivity⟩) := by
  let c : ℝ≥0 := ⟨1+ε,by positivity⟩
  let w (i : Fin d) := c/v i
  let a (z : Fin d→ℝ) (i : Fin d) := √(v i:ℝ)*z i
  have ha : Measurable a := by dsimp [a];fun_prop
  have hv (i : Fin d) : 0<(v i:ℝ) := by linarith only [hl i,hε']
  have hw (i : Fin d) : 1≤w i := (one_le_div (by exact_mod_cast hv i)).2 (by exact_mod_cast hu i)
  have he : v*w=fun _ => c := by ext i;dsimp [w];field_simp [(hv i).ne']
  have h1 := (diagonal_scale v 1).map_eq
  rw [mul_one] at h1
  have h2 := (diagonal_scale v w).map_eq
  rw [he] at h2
  have H := TraceExperiment.diagonal_domination w hw (f ∘ a) (hf.comp ha)
  have hh : ∑ i, ((w i:ℝ)-1)≤(d:ℝ)*(4*ε) := by
    have H' (i : Fin d) : (w i:ℝ)-1≤4*ε := by
      change (1+ε)/(v i:ℝ)-1≤4*ε
      apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ (hv i)).2
      nlinarith only [hl i,mul_nonneg hε (sub_nonneg.mpr (hl i)),mul_nonneg hε (sub_nonneg.mpr hε')]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => H' i)
  change ∫⁻ x,f x ∂diagLaw 0 v≤_*∫⁻ x,f x ∂diagLaw 0 (fun _ => c)
  rw [← h1,← h2,lintegral_map hf ha,lintegral_map hf ha]
  apply H.trans
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith only [hh]))) _

def shapeCost (D : ℝ) := 3*D+(2*centralMultiplier D+1)^2

theorem affineError_inflation {d : ℕ} {D L ε : ℝ} (hD : 0≤D) (hL : 0≤L) (hd : (d:ℝ)≤D*L) (hε : 0≤ε) :
    2*d*ε+affineError d D L (1+ε) 0≤shapeCost D*L*ε := by
  have hv : 0<1+ε := by positivity
  have hlog := log_le_sub_one_of_pos hv
  have hv' : 1/(1+ε)≤1 := (div_le_iff₀ hv).2 (by linarith)
  have hl : 1-1/(1+ε)≤ε := by
    rw [sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ hv]
    nlinarith only [sq_nonneg ε]
  dsimp only [affineError,shapeCost]
  rw [abs_of_nonneg (log_nonneg (by linarith)),abs_of_nonneg (sub_nonneg.mpr hv'),mul_zero,zero_div,add_zero,mul_pow,sq_sqrt hL]
  have h1 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d)
  have h2 := mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg (2*centralMultiplier D+1)) hL)
  have h3 := mul_le_mul_of_nonneg_right hd hε
  nlinarith only [h1,h2,h3,mul_nonneg (mul_nonneg hD hL) hε,mul_nonneg (mul_nonneg (sq_nonneg (2*centralMultiplier D+1)) hL) hε]

theorem gaussian_shape_compare {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosSemidef)
    {ε D L : ℝ} (hD : 0≤D) (hL : 0<L) (hd : (d:ℝ)≤D*L) (hε : 0≤ε) (hε' : ε≤1/2)
    (hl : ∀i,1-ε≤hC.isHermitian.eigenvalues i) (hu : ∀i,hC.isHermitian.eigenvalues i≤1+ε)
    {E : Set (V d)} (hE : MeasurableSet E) :
    multivariateGaussian 0 C E≤ENNReal.ofReal (exp (shapeCost D*L*ε))*stdGaussian (V d) E+
      ENNReal.ofReal (exp (2*d*ε-5*L)) := by
  let U : Matrix (Fin d) (Fin d) ℝ := hC.isHermitian.eigenvectorUnitary
  let v (i : Fin d) : ℝ≥0 := ⟨hC.isHermitian.eigenvalues i,hC.eigenvalues_nonneg i⟩
  let c : ℝ≥0 := ⟨1+ε,by positivity⟩
  let tr := mat U
  have ht := tr.measurable
  let E' := tr ⁻¹' E
  have hE' : MeasurableSet E' := hE.preimage ht
  have hU := unit_linear_image U 0
  rw [map_zero,unitary_right hC,multivariateGaussian_zero_one] at hU
  have hUE := hU.measure_preimage hE.nullMeasurableSet
  have hspec := linear_image U (Matrix.PosSemidef.diagonal (d := hC.isHermitian.eigenvalues) (hC.eigenvalues_nonneg)) 0
  rw [map_zero,← spectral_factor hC] at hspec
  have hV := (hspec.comp (TraceExperiment.diagonal_coordinates v)).measure_preimage hE.nullMeasurableSet
  have hcv : (diagLaw 0 (fun _ : Fin d => c)).map (WithLp.toLp 2)=GaussianIsotropic.affine (0 : V d) √(c:ℝ) :=
    GaussianIsotropic.product_law 0
  let F := (WithLp.toLp 2) ⁻¹' E'
  have hF : MeasurableSet F := hE'.preimage (by fun_prop)
  have hDiag := diagonal_inflation v hε hε' hl hu (F.indicator 1) (measurable_const.indicator hF)
  simp only [lintegral_indicator_one hF] at hDiag
  have htail := affine_comparison hD hL hd (0:V d) (v := c) (by change 0<1+ε;positivity)
    (by change √(1+ε)≤2; apply Real.sqrt_le_iff.mpr;constructor <;> linarith) (by simp) hE'
  rw [norm_zero] at htail
  have hmap := Measure.map_apply (μ := diagLaw 0 (fun _ : Fin d => c)) (by fun_prop : Measurable (@WithLp.toLp 2 (Fin d→ℝ))) hE'
  rw [hcv] at hmap
  change diagLaw 0 v F=multivariateGaussian 0 C E at hV
  change stdGaussian (V d) E'=stdGaussian (V d) E at hUE
  rw [← hV]
  rw [← hmap] at hDiag
  apply hDiag.trans ((mul_le_mul_right htail _).trans ?_)
  rw [mul_add,← mul_assoc,← ENNReal.ofReal_mul (exp_nonneg _),← ENNReal.ofReal_mul (exp_nonneg _),← exp_add,← exp_add,hUE]
  exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (affineError_inflation hD hL.le hd hε))) _) (by apply le_of_eq;congr 2;ring)

end
end ConfidenceBalls.Raw
