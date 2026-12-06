module

public import ConfidenceBalls.TraceMixture
public import ConfidenceBalls.TraceRidge
public import ConfidenceBalls.TraceQuantileAddition

/-! A Gaussian prior on the bias supplies a finite-sample converse. It costs
only the trace of the extra diagnostic variance to force the residual
Gaussian radius on the nominal model. -/

@[expose] public section

namespace ConfidenceBalls.TraceExperiment

open MeasureTheory ProbabilityTheory Set Matrix Real TraceGaussian TraceQuantile
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem centered_symmetric {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    MeasurePreserving (fun z : E ι => -z) (multivariateGaussian 0 C) (multivariateGaussian 0 C) := by
  have h := linear_image (-(1:Matrix ι ι ℝ)) hC 0
  have he : ⇑(mat (-(1:Matrix ι ι ℝ))) = (fun z : E ι => -z) := by
    funext z
    rw [mat_apply,Matrix.neg_mulVec,Matrix.one_mulVec]
    rfl
  simpa only [he,map_zero,neg_mul,one_mul,transpose_neg,transpose_one,mul_neg,mul_one,neg_neg] using h

theorem rotate_design (C : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (U : Matrix κ κ ℝ)
    (hu : U*Uᵀ=1) (p : E ι × E κ) :
    MeasurePreserving (fun z : E ι × E κ => (z.1,mat U z.2)) (original C (K*U) p)
      (original C K (p.1,mat U p.2)) := by
  have h := unit_linear_image U p.2
  rw [hu] at h
  have hc : MeasurePreserving (fun z : E ι × E κ => (z.1,mat U z.2)) (canonical C (K*U) p)
      (canonical C K (p.1,mat U p.2)) := by
    unfold canonical
    rw [mat_mul]
    exact (MeasurePreserving.id _).prod h
  refine ⟨by fun_prop,?_⟩
  rw [original,original,← hc.map_eq,Measure.map_map (by fun_prop) hc.measurable,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp [mat_mul]

theorem rotate_feasible (C : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (U : Matrix κ κ ℝ) (hu : U*Uᵀ=1)
    {r δ : ℝ≥0∞}
    (h : Experiment.feasible (original C K) Prod.fst univ {p | p.2=0} r δ) :
    Experiment.feasible (original C (K*U)) Prod.fst univ {p | p.2=0} r δ := by
  let f (z : E ι × E κ) := (z.1,mat U z.2)
  have hf : Measurable f := by dsimp [f]; fun_prop
  apply Sufficiency.feasible_of_simulation (fun p : E ι × E κ => original C K (p.1,mat U p.2))
    (original C (K*U)) (Kernel.deterministic f hf) _ Prod.fst univ {p | p.2=0}
  · obtain ⟨k,hk,hcov,hw⟩ := h
    exact ⟨k,hk,fun p _ => hcov _ trivial,fun p hp => hw (p.1,mat U p.2) (by
      change mat U p.2=0; rw [show p.2=0 from hp,map_zero])⟩
  · intro p
    rw [Measure.deterministic_comp_eq_map]
    exact (rotate_design C K U hu p).map_eq

theorem posterior_tail {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ)
    (unit : E ι) (hunit : unit≠0) (v : κ → ℝ≥0) (hv : ∀ i, 1≤v i)
    {r : ℝ} (hr : 0≤r) {δ : ℝ≥0∞} (hδ : 0<δ)
    (h : Experiment.feasible (original C K) Prod.fst univ {p | p.2=0} (ENNReal.ofReal r) δ) :
    let G := C+K*diagonal (fun i => 1-(v i:ℝ)⁻¹)*Kᵀ
    (multivariateGaussian (0:E ι) G) {g | r<‖g‖} ≤
      9*ENNReal.ofReal (exp ((∑ i, ((v i:ℝ)-1))/2))*δ := by
  let w (i : κ) := ((v i):ℝ)⁻¹
  let R := C+K*diagonal (fun i => 1-w i)*Kᵀ
  let gLaw := multivariateGaussian (0:E ι) R
  let dLaw := multivariateGaussian (0:E κ) (1:Matrix κ κ ℝ)
  let m (d : E κ) := mat K (mat (diagonal w) d)
  let Z := ENNReal.ofReal (exp ((∑ i, ((v i:ℝ)-1))/2))
  have hR : R.PosSemidef := hC.add (cov_image K (Matrix.PosSemidef.diagonal fun i =>
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hv i))))
  have h' : Experiment.feasible (fun s : E ι × E κ => (noise C K s.2).map (shifted s.1))
      Prod.fst univ (Prod.snd ⁻¹' ({0}:Set (E κ))) (ENNReal.ofReal r) δ := by
    rw [show (fun s : E ι × E κ => (noise C K s.2).map (shifted s.1))=original C K from
      funext fun s => noise_law C K s.1 s.2]
    exact h
  obtain ⟨k,hk,hall,hzero⟩ := arbitrary_diagnostic_offset unit hunit volume
    (multivariateGaussian 0 (C+K*Kᵀ)) (noise C K) (noise_first hC K) {0} hδ h'
  let _ := hk
  have hz := hzero 0 (mem_singleton _)
  rw [noise_second] at hz
  let miss (d : E κ) := ∫⁻ g, failAt k ⊤ (m d+g,d) ∂gLaw
  have hm : Measurable miss :=
    (show Measurable (fun z : E κ × E ι => failAt k ⊤ (m z.1+z.2,z.1)) from
      (measurable_failAt _ _).comp (by dsimp [m]; fun_prop)).lintegral_prod_right'
  have hmix : ∫⁻ d, miss d ∂dLaw ≤ Z*(2*δ+δ) := conditional_test hC K v hv _ (measurable_failAt _ _) hall
  have hpoint (d : E κ) : gLaw {g | r<‖g‖} ≤ wideAt k (ENNReal.ofReal r) d + 2*miss d :=
    SingleLower.fixed_diagnostic_reflection _ (centered_symmetric hR) (k d) (m d) hr
  have hin := lintegral_mono (μ := dLaw) hpoint
  rw [lintegral_const,measure_univ,mul_one,lintegral_add_left (measurable_wideAt _ _),
    lintegral_const_mul 2 hm] at hin
  have hZ : 1≤Z := ENNReal.one_le_ofReal.mpr (one_le_exp (by
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (by exact_mod_cast hv i)))
  have hx : 2*δ+δ≤Z*(2*δ+δ) := by simpa using mul_le_mul_left hZ (2*δ+δ)
  apply hin.trans
  calc
    _ ≤ Z*(2*δ+δ)+2*(Z*(2*δ+δ)) := add_le_add (hz.trans hx) (mul_le_mul_right hmix _)
    _ = _ := by ring

/-- Finite nominal lower bound for any positive ridge coefficient. -/
theorem ridge_lower {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ)
    (unit : E ι) (hunit : unit≠0) (L : ℝ) {t : ℝ} (ht : 0<t) :
    ENNReal.ofReal (normQuantile 0 (C+TraceRidge.gain K t) (L-t*(K*Kᵀ).trace/2-log 9))
      ≤ width C K L := by
  let v (i : κ) : ℝ≥0 := ⟨TraceRidge.variance K t i,zero_le_one.trans (TraceRidge.one_le_variance K ht.le i)⟩
  have hv i : 1≤v i := by exact_mod_cast TraceRidge.one_le_variance K ht.le i
  have he : (∑ i, ((v i:ℝ)-1))=t*(K*Kᵀ).trace := TraceRidge.sum_excess K t
  let G := C+TraceRidge.gain K t
  apply le_sInf
  intro cap hcap
  by_cases hinf : cap=⊤
  · simp [hinf]
  let r := cap.toReal
  have hr : 0≤r := ENNReal.toReal_nonneg
  have hr' : ENNReal.ofReal r=cap := ENNReal.ofReal_toReal hinf
  have hh := rotate_feasible C K _ (TraceRidge.basis_right K) hcap
  rw [← hr'] at hh
  have hp := posterior_tail hC (TraceRidge.design K) unit hunit v hv hr
    (ENNReal.ofReal_pos.mpr (exp_pos _)) hh
  change (multivariateGaussian 0 G) {g | r<‖g‖} ≤ 9*ENNReal.ofReal (exp ((∑ i, ((v i:ℝ)-1))/2))*
    ENNReal.ofReal (exp (-L)) at hp
  rw [he] at hp
  have hs : (multivariateGaussian 0 G).real {g | r<‖g‖} ≤ exp (-(L-t*(K*Kᵀ).trace/2-log 9)) := by
    have hreal := (ENNReal.toReal_mono (by finiteness) hp)
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,
      ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_ofNat] at hreal
    apply hreal.trans_eq
    rw [show -(L-t*(K*Kᵀ).trace/2-log 9) = log 9 + t*(K*Kᵀ).trace/2+(-L) by ring,
      exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<9)]
  rw [← hr']
  apply ENNReal.ofReal_le_ofReal
  exact csInf_le ⟨0,fun _ h => h.1⟩ ⟨hr,hs⟩

end
end ConfidenceBalls.TraceExperiment
