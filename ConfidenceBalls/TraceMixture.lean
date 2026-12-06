module

public import ConfidenceBalls.TraceExperiment
public import ConfidenceBalls.TraceAveraging
public import ConfidenceBalls.TracePosterior
public import ConfidenceBalls.TraceGainMoment

/-! Averaging the unrestricted biases against a Gaussian prior leaves a
known conditional covariance for the trusted error. The likelihood cost
of restoring the nominal diagnostic is at most half the trace increment. -/

@[expose] public section

namespace ConfidenceBalls.TraceExperiment

open MeasureTheory ProbabilityTheory Set Matrix Real TraceGaussian TraceGain
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def noise (C : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (b : E κ) :=
  ((multivariateGaussian 0 C).prod (multivariateGaussian 0 (1:Matrix κ κ ℝ))).map
    (fun z : E ι × E κ => (z.1+mat K z.2,b+z.2))

instance (C : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (b : E κ) : IsProbabilityMeasure (noise C K b) := by
  unfold noise
  infer_instance

theorem noise_law (C : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (θ : E ι) (b : E κ) :
    (noise C K b).map (shifted θ) = original C K (θ,b) := by
  have hc := (translate 0 (θ-mat K b) C).map_eq
  have hd := (translate 0 b (1:Matrix κ κ ℝ)).map_eq
  simp only [add_zero] at hc hd
  rw [noise,Measure.map_map (by unfold shifted; fun_prop) (by fun_prop),original,canonical]
  dsimp only [Prod.fst,Prod.snd]
  rw [← hc,← hd,Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp [shifted,Prod.map,map_add]
  abel

theorem noise_first {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ) (b : E κ) :
    (noise C K b).map Prod.fst = multivariateGaussian 0 (C+K*Kᵀ) := by
  have hK : (K*Kᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose K
  have hp := unit_linear_image K 0
  rw [map_zero] at hp
  have h := (independent_sum 0 0 hC hK).comp ((MeasurePreserving.id _).prod hp)
  simp only [add_zero] at h
  rw [noise,Measure.map_map measurable_fst (by fun_prop)]
  exact h.map_eq

theorem noise_second (C : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) :
    (noise C K 0).map Prod.snd = multivariateGaussian 0 (1:Matrix κ κ ℝ) := by
  rw [noise,Measure.map_map measurable_snd (by fun_prop)]
  simp [Function.comp_def]

private theorem residual_push {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ)
    (w : κ → ℝ) (hw : ∀ i, 0≤w i) :
    MeasurePreserving (fun z : E ι × E κ => z.1+mat K z.2)
      ((multivariateGaussian 0 C).prod (multivariateGaussian 0 (diagonal w)))
      (multivariateGaussian 0 (C+K*diagonal w*Kᵀ)) := by
  have hW : (diagonal w).PosSemidef := Matrix.PosSemidef.diagonal hw
  have hp := linear_image K hW 0
  rw [map_zero] at hp
  have h := (independent_sum 0 0 hC (cov_image K hW)).comp ((MeasurePreserving.id _).prod hp)
  simp only [add_zero] at h
  exact h

/-- Apply the uniform coverage bound to every Gaussian bias in the prior,
then change only the marginal law of the diagnostic. -/
theorem conditional_test {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ)
    (v : κ → ℝ≥0) (hv : ∀ i, 1≤v i) (f : E ι × E κ → ℝ≥0∞) (hf : Measurable f) {δ : ℝ≥0∞}
    (hsmall : ∀ b, ∫⁻ y, f y ∂noise C K b ≤ δ) :
    let w := fun i => ((v i):ℝ)⁻¹
    let G := multivariateGaussian 0 (C+K*diagonal (fun i => 1-w i)*Kᵀ)
    ∫⁻ d, ∫⁻ g, f (mat K (mat (diagonal w) d)+g,d) ∂G ∂multivariateGaussian 0 (1:Matrix κ κ ℝ)
      ≤ ENNReal.ofReal (exp ((∑ i, ((v i:ℝ)-1))/2))*δ := by
  let w := fun i => ((v i):ℝ)⁻¹
  let q := multivariateGaussian (0:E ι) C
  let zLaw := multivariateGaussian (0:E κ) (1:Matrix κ κ ℝ)
  let bias := multivariateGaussian (0:E κ) (diagonal (fun i => (v i:ℝ)-1))
  let diag := multivariateGaussian (0:E κ) (diagonal (fun i => (v i:ℝ)))
  let res := multivariateGaussian (0:E κ) (diagonal (fun i => 1-w i))
  let G := multivariateGaussian (0:E ι) (C+K*diagonal (fun i => 1-w i)*Kᵀ)
  let F (z : E κ × E κ) := ∫⁻ g, f (g+mat K z.1,z.2) ∂q
  have hF : Measurable F := (show Measurable (fun z : (E κ × E κ) × E ι =>
    f (z.2+mat K z.1.1,z.1.2)) from hf.comp (by fun_prop)).lintegral_prod_right'
  have hprior : ∫⁻ z, F z ∂(zLaw.prod bias).map (fun z => (z.1,z.1+z.2)) ≤ δ := by
    rw [lintegral_map hF (by fun_prop),lintegral_prod_symm' (fun z : E κ × E κ => F (z.1,z.1+z.2)) (hF.comp (by fun_prop))]
    apply (lintegral_mono (g := fun _ => δ) _).trans (by simp)
    intro b
    apply le_of_eq_of_le _ (hsmall b)
    rw [noise,lintegral_map hf (by fun_prop),lintegral_prod_symm _ (show AEMeasurable
      (fun z : E ι × E κ => f (z.1+mat K z.2,b+z.2)) _ from (hf.comp (by fun_prop)).aemeasurable)]
    simp only [F,add_comm b]
    rfl
  have he := posterior_pair (fun i => (v i:ℝ)) (fun i => by exact_mod_cast hv i)
  change ∫⁻ z, F z ∂_ ≤ δ at hprior
  dsimp only [zLaw,bias] at hprior
  rw [he,lintegral_map hF (by fun_prop),lintegral_prod _ (show AEMeasurable
    (fun z : E κ × E κ => F (mat (diagonal w) z.1+z.2,z.1)) _ from (hF.comp (by fun_prop)).aemeasurable)] at hprior
  have hw (i : κ) : 0≤1-w i := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hv i))
  let g (d : E κ) := ∫⁻ x, f (mat K (mat (diagonal w) d)+x,d) ∂G
  have hg : Measurable g := (show Measurable (fun x : E κ × E ι =>
    f (mat K (mat (diagonal w) x.1)+x.2,x.1)) from hf.comp (by fun_prop)).lintegral_prod_right'
  have hcond (d : E κ) : g d=∫⁻ z, F (mat (diagonal w) d+z,d) ∂res := by
    dsimp only [g,G]
    rw [← (residual_push hC K _ hw).map_eq,lintegral_map (show Measurable (fun y : E ι => f (mat K (mat (diagonal w) d)+y,d)) from hf.comp (by fun_prop)) (by fun_prop),
      lintegral_prod_symm _ (show AEMeasurable (fun z : E ι × E κ =>
        f (mat K (mat (diagonal w) d)+(z.1+mat K z.2),d)) _ from (hf.comp (by fun_prop)).aemeasurable)]
    apply lintegral_congr
    intro z
    apply lintegral_congr
    intro e
    dsimp only [F]
    rw [map_add]
    congr 2
    abel
  have hc : ∫⁻ d, g d ∂diag ≤ δ := by
    simpa only [hcond,diag,res] using hprior
  exact (diagnostic_domination v hv g hg).trans (mul_le_mul_right hc _)

end
end ConfidenceBalls.TraceExperiment
