module

public import ConfidenceBalls.SingleUpperRule

/-! Exact change of units for the complete two-study experiment. Dilation
transports arbitrary randomized kernels, including whole-space reports. -/

@[expose] public section

namespace ConfidenceBalls.SingleUpper

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

noncomputable section

def gaussianSD {d : ℕ} (σ : ℝ) (m : Vec d) : Measure (Vec d) :=
  (stdGaussian (Vec d)).map (fun z => m+σ • z)

instance {d : ℕ} (σ : ℝ) (m : Vec d) : IsProbabilityMeasure (gaussianSD σ m) := by
  unfold gaussianSD
  infer_instance

def lawSD {d : ℕ} (σ : ℝ) (p : Vec d × Vec d) : Measure (Vec d × Vec d) :=
  (gaussianSD σ p.1).prod (gaussianSD σ (p.1+p.2))

theorem lawSD_one {d : ℕ} (p : Vec d × Vec d) : lawSD 1 p = law p.1 p.2 := by
  simp [lawSD,gaussianSD,law,normal_is_shift]

def dilate {d : ℕ} (c : ℝ) (p : Vec d × Vec d) : Vec d × Vec d := (c • p.1,c • p.2)
def dilateReport {d : ℕ} (c : ℝ) (z : Vec d × ℝ≥0∞) := (c • z.1,ENNReal.ofReal c*z.2)

@[fun_prop] theorem measurable_dilate (d : ℕ) (c : ℝ) : Measurable (@dilate d c) := by
  unfold dilate
  fun_prop

@[fun_prop] theorem measurable_dilateReport (d : ℕ) (c : ℝ) : Measurable (@dilateReport d c) := by
  unfold dilateReport
  fun_prop

theorem dilate_cancel {d : ℕ} {c : ℝ} (hc : 0 < c) (p : Vec d × Vec d) :
    dilate c⁻¹ (dilate c p) = p := by simp [dilate,smul_smul,hc.ne']

theorem dilate_image_cancel {d : ℕ} {c : ℝ} (hc : 0 < c) (A : Set (Vec d × Vec d)) :
    dilate c⁻¹ '' (dilate c '' A) = A := by
  rw [Set.image_image]
  simp [dilate_cancel hc]

theorem gaussianSD_dilate {d : ℕ} (m : Vec d) (c σ : ℝ) :
    MeasurePreserving (fun z : Vec d => c • z) (gaussianSD σ m) (gaussianSD (c*σ) (c • m)) := by
  refine ⟨by fun_prop,?_⟩
  rw [gaussianSD,gaussianSD,Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def,smul_add,smul_smul]

theorem lawSD_dilate {d : ℕ} (p : Vec d × Vec d) (c σ : ℝ) :
    MeasurePreserving (dilate c) (lawSD σ p) (lawSD (c*σ) (dilate c p)) := by
  have h := (gaussianSD_dilate p.1 c σ).prod (gaussianSD_dilate (p.1+p.2) c σ)
  simp only [smul_add] at h
  unfold lawSD dilate
  convert h using 1
  funext ⟨_,_⟩
  rfl

theorem failure_dilate {d : ℕ} {c : ℝ} (hc : 0 < c) (θ : Vec d) (r : ℝ≥0∞) :
    dilateReport c ⁻¹' Experiment.failure (c • θ) (ENNReal.ofReal c*r) = Experiment.failure θ r := by
  ext z
  change ENNReal.ofReal c*z.2 < edist (c • z.1) (c • θ) ∨ ENNReal.ofReal c*r < ENNReal.ofReal c*z.2 ↔ _
  have hd : edist (c • z.1) (c • θ)=ENNReal.ofReal c*edist z.1 θ := by
    rw [edist_dist,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc,ENNReal.ofReal_mul hc.le,
      edist_dist,dist_eq_norm]
  rw [hd]
  simp only [ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top]
  rfl

def dilateRule {d : ℕ} (c : ℝ) (κ : Experiment.Rule (Vec d × Vec d) (Vec d)) :
    Experiment.Rule (Vec d × Vec d) (Vec d) :=
  (κ.comap (dilate c⁻¹) (measurable_dilate _ _)).map (dilateReport c)

instance {d : ℕ} (c : ℝ) (κ : Experiment.Rule (Vec d × Vec d) (Vec d)) [IsMarkovKernel κ] :
    IsMarkovKernel (dilateRule c κ) :=
  Kernel.IsMarkovKernel.map _ (measurable_dilateReport _ _)

theorem risk_dilate {d : ℕ} {c : ℝ} (hc : 0 < c) (σ : ℝ)
    (κ : Experiment.Rule (Vec d × Vec d) (Vec d)) (p : Vec d × Vec d) (r : ℝ≥0∞) :
    (dilateRule c κ ∘ₘ lawSD (c*σ) (dilate c p))
        (Experiment.failure (c • p.1) (ENNReal.ofReal c*r)) =
      (κ ∘ₘ lawSD σ p) (Experiment.failure p.1 r) := by
  let F := Experiment.failure (c • p.1) (ENNReal.ofReal c*r)
  have hF : MeasurableSet F := Experiment.measurable_failure _ _
  rw [← (lawSD_dilate p c σ).map_eq,Measure.bind_apply hF (Kernel.aemeasurable _),
    lintegral_map ((dilateRule c κ).measurable_coe hF) (measurable_dilate _ _),
    Measure.bind_apply (Experiment.measurable_failure _ _) κ.aemeasurable]
  apply lintegral_congr
  intro x
  rw [dilateRule,Kernel.map_apply' _ (measurable_dilateReport _ _) _ hF,Kernel.comap_apply',
    dilate_cancel hc,failure_dilate hc]

theorem valid_dilate {d : ℕ} {c : ℝ} (hc : 0 < c) {σ : ℝ}
    {κ : Experiment.Rule (Vec d × Vec d) (Vec d)} {A : Set (Vec d × Vec d)} {r δ : ℝ≥0∞}
    (h : Experiment.valid (lawSD σ) Prod.fst κ A r δ) :
    Experiment.valid (lawSD (c*σ)) Prod.fst (dilateRule c κ) (dilate c '' A) (ENNReal.ofReal c*r) δ := by
  rintro _ ⟨p,hp,rfl⟩
  exact (risk_dilate hc σ κ p r).le.trans (h p hp)

theorem feasible_dilate {d : ℕ} {c : ℝ} (hc : 0 < c) {σ : ℝ}
    {A H : Set (Vec d × Vec d)} {r δ : ℝ≥0∞}
    (h : Experiment.feasible (lawSD σ) Prod.fst A H r δ) :
    Experiment.feasible (lawSD (c*σ)) Prod.fst (dilate c '' A) (dilate c '' H) (ENNReal.ofReal c*r) δ := by
  obtain ⟨κ,hκ,hcov,hw⟩ := h
  let _ := hκ
  refine ⟨dilateRule c κ,inferInstance,?_,valid_dilate hc hw⟩
  simpa only [ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc)] using valid_dilate hc hcov

theorem radius_dilate_le {d : ℕ} {c : ℝ} (hc : 0 < c) (σ : ℝ) (A H : Set (Vec d × Vec d))
    (δ : ℝ≥0∞) :
    Experiment.radius (lawSD (c*σ)) Prod.fst (dilate c '' A) (dilate c '' H) δ ≤
      ENNReal.ofReal c*Experiment.radius (lawSD σ) Prod.fst A H δ := by
  unfold Experiment.radius
  conv_rhs => rw [sInf_eq_iInf']
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr hc)
    ENNReal.ofReal_ne_top]
  refine le_iInf ?_
  rintro ⟨r,hr⟩
  exact sInf_le (feasible_dilate hc hr)

theorem radius_dilate {d : ℕ} {c : ℝ} (hc : 0 < c) (σ : ℝ) (A H : Set (Vec d × Vec d))
    (δ : ℝ≥0∞) :
    Experiment.radius (lawSD (c*σ)) Prod.fst (dilate c '' A) (dilate c '' H) δ =
      ENNReal.ofReal c*Experiment.radius (lawSD σ) Prod.fst A H δ := by
  apply le_antisymm (radius_dilate_le hc ..)
  have h := radius_dilate_le (inv_pos.mpr hc) (c*σ) (dilate c '' A) (dilate c '' H) δ
  rw [inv_mul_cancel_left₀ hc.ne',dilate_image_cancel hc,dilate_image_cancel hc,
    ENNReal.ofReal_inv_of_pos hc] at h
  exact (mul_le_mul_right h (ENNReal.ofReal c)).trans_eq
    (ENNReal.mul_inv_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top)

/-- Membership of the scaled squared bias in any prescribed set. Singletons
give exact shells, while lower intervals give nested bias balls. -/
def biasRegion (d : ℕ) (n L : ℝ) (S : Set ℝ) : Set (Vec d × Vec d) :=
  {p | n*‖p.2‖^2/L ∈ S}

theorem image_biasRegion (d : ℕ) {n c : ℝ} (hc : 0 < c) (hnc : n*c^2=1)
    (L : ℝ) (S : Set ℝ) :
    dilate c '' biasRegion d 1 L S = biasRegion d n L S := by
  have he (p : Vec d × Vec d) : dilate c p ∈ biasRegion d n L S ↔ p ∈ biasRegion d 1 L S := by
    change n*‖c • p.2‖^2/L ∈ S ↔ 1*‖p.2‖^2/L ∈ S
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,mul_pow,← mul_assoc,hnc]
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (he z).2 hz
  · intro hp
    have hc' : dilate c (dilate c⁻¹ p)=p := by
      simpa only [inv_inv] using dilate_cancel (inv_pos.mpr hc) p
    exact ⟨dilate c⁻¹ p,(he _).1 (by rwa [hc']),hc'⟩

/-- At precision n, the same finite- or infinite-sample confidence problem
has radius exactly 1/√n times the unit-variance radius at normalized bias B. -/
theorem radius_precision (d : ℕ) {n : ℝ} (hn : 0 < n) (L : ℝ) (S : Set ℝ) (δ : ℝ≥0∞) :
    Experiment.radius (lawSD (1/√n)) Prod.fst Set.univ (biasRegion d n L S) δ =
      ENNReal.ofReal (1/√n) *
        Experiment.radius (fun p : Vec d × Vec d => law p.1 p.2) Prod.fst Set.univ (biasRegion d 1 L S) δ := by
  let c := 1/√n
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : n*c^2=1 := by dsimp [c]; rw [div_pow,sq_sqrt hn.le]; field_simp
  have hcov : dilate c '' (Set.univ : Set (Vec d × Vec d)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    refine ⟨dilate c⁻¹ p,trivial,?_⟩
    simpa only [inv_inv] using dilate_cancel (inv_pos.mpr hc) p
  have h := radius_dilate hc 1 Set.univ (biasRegion d 1 L S) δ
  rw [hcov,image_biasRegion _ hc hc',mul_one] at h
  rw [show (lawSD 1 : Vec d × Vec d → Measure (Vec d × Vec d)) = (fun p => law p.1 p.2) from funext lawSD_one] at h
  exact h

end
end ConfidenceBalls.SingleUpper
