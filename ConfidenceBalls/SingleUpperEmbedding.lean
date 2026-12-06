module

public import ConfidenceBalls.SingleUpperRule
public import Mathlib.Probability.Kernel.Composition.Prod

/-! Adding one independent coordinate embeds an exact bias sphere into
any larger sphere in the next dimension. The reduction applies to arbitrary
randomized honest balls and preserves the radius of every report. -/

@[expose] public section

namespace ConfidenceBalls.SingleUpper

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

noncomputable section

def prepend {d : ℕ} (a : ℝ) (x : Vec d) : Vec (d+1) :=
  WithLp.toLp 2 (Fin.cons a (fun i => x i))

def dropFirst {d : ℕ} (x : Vec (d+1)) : Vec d := WithLp.toLp 2 (fun i => x i.succ)

@[fun_prop] theorem measurable_prepend {d : ℕ} :
    Measurable (fun p : ℝ × Vec d => prepend p.1 p.2) := by
  apply (show Measurable (@WithLp.toLp 2 (Fin (d+1) → ℝ)) by fun_prop).comp
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (measurable_fst : Measurable (@Prod.fst ℝ (Vec d)))
  · simpa only [Fin.cons_succ] using (show Measurable (fun p : ℝ × Vec d => p.2 j) by fun_prop)

@[fun_prop] theorem measurable_dropFirst (d : ℕ) : Measurable (@dropFirst d) := by
  unfold dropFirst
  fun_prop

theorem prepend_norm (a : ℝ) {d : ℕ} (x : Vec d) : ‖prepend a x‖^2=a^2+‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq]
  simp [prepend]

theorem dropFirst_dist {d : ℕ} (x : Vec (d+1)) (θ : Vec d) :
    edist (dropFirst x) θ ≤ edist x (prepend 0 θ) := by
  rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm]
  apply ENNReal.ofReal_le_ofReal
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  simp [prepend,dropFirst,sq_nonneg]

def packRows {d : ℕ} (p : Fin d → ℝ × ℝ) : Vec d × Vec d :=
  (WithLp.toLp 2 (fun i => (p i).1),WithLp.toLp 2 (fun i => (p i).2))

def unpackRows {d : ℕ} (p : Vec d × Vec d) (i : Fin d) : ℝ × ℝ := (p.1 i,p.2 i)

@[fun_prop] theorem measurable_packRows (d : ℕ) : Measurable (@packRows d) := by
  unfold packRows
  fun_prop

@[fun_prop] theorem measurable_unpackRows (d : ℕ) : Measurable (@unpackRows d) := by
  unfold unpackRows
  fun_prop

abbrev rows {d : ℕ} (θ b : Vec d) := StudyDifference.experiment (fun i => θ i) (fun i => b i) 1 1

theorem pack_law {d : ℕ} (θ b : Vec d) : MeasurePreserving packRows (rows θ b) (law θ b) := by
  let z := fun x : Fin d → ℝ => WithLp.toLp 2 x
  have hz (v : Vec d) : MeasurePreserving z (GaussianNorm.law (fun i => v i)) (normal v) :=
    ⟨by dsimp [z]; fun_prop,rfl⟩
  exact ((hz θ).prod (hz (θ+b))).comp (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun i => gaussianReal (θ i) 1) (fun i => gaussianReal ((θ+b) i) 1))

theorem unpack_law {d : ℕ} (θ b : Vec d) : MeasurePreserving unpackRows (law θ b) (rows θ b) := by
  refine ⟨measurable_unpackRows _,?_⟩
  rw [← (pack_law θ b).map_eq,Measure.map_map (measurable_unpackRows _) (measurable_packRows _)]
  exact Measure.map_id

def extraRow (m : ℝ) := StudyDifference.row 0 m 1 1

instance (m : ℝ) : IsProbabilityMeasure (extraRow m) := by
  unfold extraRow StudyDifference.row
  infer_instance

def augment {d : ℕ} (p : (ℝ × ℝ) × (Vec d × Vec d)) : Vec (d+1) × Vec (d+1) :=
  (prepend p.1.1 p.2.1,prepend p.1.2 p.2.2)

@[fun_prop] theorem measurable_augment (d : ℕ) : Measurable (@augment d) := by
  exact (measurable_prepend.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    (measurable_prepend.comp (measurable_fst.snd.prodMk measurable_snd.snd))

/-- The extra observation is sampled independently of both original vectors. -/
theorem augment_law {d : ℕ} (θ b : Vec d) (m : ℝ) :
    MeasurePreserving augment ((extraRow m).prod (law θ b)) (law (prepend 0 θ) (prepend m b)) := by
  let μ (i : Fin (d+1)) := StudyDifference.row (prepend 0 θ i) (prepend m b i) 1 1
  let _ (i : Fin (d+1)) : IsProbabilityMeasure (μ i) := by dsimp [μ,StudyDifference.row]; infer_instance
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ × ℝ) 0).symm
  have he : MeasurePreserving e ((extraRow m).prod (rows θ b)) (rows (prepend 0 θ) (prepend m b)) := by
    have hh := (measurePreserving_piFinSuccAbove μ 0).symm
    simpa [e,μ,prepend,extraRow,rows,StudyDifference.experiment] using hh
  have hg := (pack_law (prepend 0 θ) (prepend m b)).comp
    (he.comp ((MeasurePreserving.id (extraRow m)).prod (unpack_law θ b)))
  convert hg using 1
  funext ⟨⟨a,c⟩,⟨x,y⟩⟩
  apply Prod.ext
  · ext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [Function.comp_def,augment,prepend,e,packRows,unpackRows,
        MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  · ext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [Function.comp_def,augment,prepend,e,packRows,unpackRows,
        MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

def sampleExtra (d : ℕ) (m : ℝ) : Kernel (Vec d × Vec d) ((ℝ × ℝ) × (Vec d × Vec d)) :=
  (Kernel.const _ (extraRow m)) ×ₖ Kernel.id

instance (d : ℕ) (m : ℝ) : IsMarkovKernel (sampleExtra d m) := by
  unfold sampleExtra
  infer_instance

theorem sampleExtra_comp (d : ℕ) (m : ℝ) (ν : Measure (Vec d × Vec d)) [IsProbabilityMeasure ν] :
    sampleExtra d m ∘ₘ ν = (extraRow m).prod ν := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),Measure.prod_apply_symm hs]
  apply lintegral_congr
  intro x
  rw [sampleExtra,Kernel.prod_apply,Kernel.const_apply,Kernel.id_apply,Measure.prod_dirac,
    Measure.map_apply measurable_prodMk_right hs]

def augmentKernel (d : ℕ) (m : ℝ) : Kernel (Vec d × Vec d) (Vec (d+1) × Vec (d+1)) :=
  (sampleExtra d m).map augment

instance (d : ℕ) (m : ℝ) : IsMarkovKernel (augmentKernel d m) :=
  Kernel.IsMarkovKernel.map _ (measurable_augment _)

theorem augmentKernel_comp {d : ℕ} (θ b : Vec d) (m : ℝ) :
    augmentKernel d m ∘ₘ law θ b = law (prepend 0 θ) (prepend m b) := by
  rw [augmentKernel,← Measure.map_comp _ _ (measurable_augment _),sampleExtra_comp]
  exact (augment_law θ b m).map_eq

def trimReport {d : ℕ} (p : Vec (d+1) × ℝ≥0∞) := (dropFirst p.1,p.2)

@[fun_prop] theorem measurable_trimReport (d : ℕ) : Measurable (@trimReport d) :=
  ((measurable_dropFirst _).comp measurable_fst).prodMk measurable_snd

def embedRule {d : ℕ} (m : ℝ) (κ : Experiment.Rule (Vec (d+1) × Vec (d+1)) (Vec (d+1))) :
    Experiment.Rule (Vec d × Vec d) (Vec d) :=
  (κ.map trimReport) ∘ₖ augmentKernel d m

instance {d : ℕ} (m : ℝ) (κ : Experiment.Rule (Vec (d+1) × Vec (d+1)) (Vec (d+1))) [IsMarkovKernel κ] :
    IsMarkovKernel (embedRule m κ) := by
  let _ := Kernel.IsMarkovKernel.map κ (measurable_trimReport d)
  unfold embedRule
  infer_instance

theorem embed_risk {d : ℕ} (θ b : Vec d) (m : ℝ)
    (κ : Experiment.Rule (Vec (d+1) × Vec (d+1)) (Vec (d+1))) (r : ℝ≥0∞) :
    (embedRule m κ ∘ₘ law θ b) (Experiment.failure θ r) ≤
      (κ ∘ₘ law (prepend 0 θ) (prepend m b)) (Experiment.failure (prepend 0 θ) r) := by
  rw [embedRule,← Measure.comp_assoc,augmentKernel_comp,← Measure.map_comp _ _ (measurable_trimReport _),
    Measure.map_apply (measurable_trimReport _) (Experiment.measurable_failure _ _)]
  apply measure_mono
  intro p hp
  exact hp.imp (fun h => h.trans_le (dropFirst_dist _ _)) id

/-- Adding an independent row with known bias makes a smaller exact-sphere
problem a statistical subexperiment of any larger exact sphere. -/
theorem radius_embed_shell {d : ℕ} {L B₀ B : ℝ} (hL : 0 < L) (hB : B₀ ≤ B) (δ : ℝ≥0∞) :
    Experiment.radius (fun p : Vec d × Vec d => law p.1 p.2) Prod.fst Set.univ {p | ‖p.2‖^2/L = B₀} δ ≤
      Experiment.radius (fun p : Vec (d+1) × Vec (d+1) => law p.1 p.2) Prod.fst Set.univ
        {p | ‖p.2‖^2/L = B} δ := by
  let m := √((B-B₀)*L)
  have hm : m^2=(B-B₀)*L := sq_sqrt (mul_nonneg (sub_nonneg.mpr hB) hL.le)
  apply sInf_le_sInf
  rintro r ⟨κ,hκ,hcov,hw⟩
  let _ := hκ
  refine ⟨embedRule m κ,inferInstance,?_,?_⟩
  · rintro ⟨θ,b⟩ _
    exact (embed_risk θ b m κ ⊤).trans (hcov (prepend 0 θ,prepend m b) trivial)
  · rintro ⟨θ,b⟩ hb
    apply (embed_risk θ b m κ r).trans (hw (prepend 0 θ,prepend m b) ?_)
    change ‖b‖^2/L = B₀ at hb
    change ‖prepend m b‖^2/L = B
    rw [prepend_norm,hm,add_div,mul_div_cancel_right₀ _ hL.ne',hb]
    ring

end
end ConfidenceBalls.SingleUpper
