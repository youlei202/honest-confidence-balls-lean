module

public import ConfidenceBalls.TraceCovariance
public import ConfidenceBalls.Orbit

/-! Embedding exact bias-Gram orbits by appending independent rows with
known means. The padding experiment is available at every finite dimension. -/

@[expose] public section

namespace ConfidenceBalls.OrbitPadding

open Matrix MeasureTheory ProbabilityTheory Set TraceGaussian TraceCovariance
open scoped ENNReal MatrixOrder

noncomputable section

variable {ι κ η X : Type*} [Fintype ι] [Fintype κ] [Fintype η] [MeasurableSpace X]

def law (row : ℝ → (κ → ℝ) → Measure X) (p : E ι × Matrix ι κ ℝ) :=
  Measure.pi (fun i => row (p.1 i) (p.2 i))

instance (row : ℝ → (κ → ℝ) → Measure X) [h : ∀ t b, IsProbabilityMeasure (row t b)] (p : E ι × Matrix ι κ ℝ) :
    IsProbabilityMeasure (law row p) := by
  let _ (i : ι) : IsProbabilityMeasure (row (p.1 i) (p.2 i)) := h _ _
  unfold law
  infer_instance

def orbit (ι : Type*) [Fintype ι] (B : Matrix κ κ ℝ) : Set (E ι × Matrix ι κ ℝ) :=
  {p | Studies.diagGram p.2=B}

def stack (M : Matrix ι κ ℝ) (N : Matrix η κ ℝ) : Matrix (ι ⊕ η) κ ℝ := Sum.elim M N

omit [Fintype κ] in
theorem stack_gram (M : Matrix ι κ ℝ) (N : Matrix η κ ℝ) :
    Studies.diagGram (stack M N) = Studies.diagGram M+Studies.diagGram N := by
  ext i j
  change (∑ r : ι ⊕ η, stack M N r i*stack M N r j) = (∑ r : ι, M r i*M r j)+(∑ r : η, N r i*N r j)
  rw [Fintype.sum_sum_type]
  rfl

def extend (p : E ι × Matrix ι κ ℝ) (N : Matrix η κ ℝ) : E (ι ⊕ η) × Matrix (ι ⊕ η) κ ℝ :=
  (pack (p.1,0),stack p.2 N)

private theorem trim_dist (x : E (ι ⊕ η)) (t : E ι) :
    edist (unpack x).1 t ≤ edist x (pack (t,0)) := by
  rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm]
  apply ENNReal.ofReal_le_ofReal
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type]
  simp [unpack,pack]
  positivity

omit [Fintype κ] in
private theorem append_law (row : ℝ → (κ → ℝ) → Measure X)
    [hrow : ∀ t b, IsProbabilityMeasure (row t b)] (p : E ι × Matrix ι κ ℝ) (N : Matrix η κ ℝ) :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ η => X)).symm
      ((law row p).prod (law row (0,N))) (law row (extend p N)) := by
  let μ (i : ι ⊕ η) := row ((extend p N).1 i) ((extend p N).2 i)
  let _ (i : ι ⊕ η) : IsProbabilityMeasure (μ i) := hrow _ _
  exact measurePreserving_sumPiEquivProdPi_symm μ

omit [Fintype κ] in
/-- A ball at a larger exact orbit supplies a ball at the retained orbit.
The row law may have arbitrary dependence among observation columns. -/
theorem radius_stack (row : ℝ → (κ → ℝ) → Measure X) [∀ t b, IsProbabilityMeasure (row t b)]
    (B : Matrix κ κ ℝ) (N : Matrix η κ ℝ) (δ : ℝ≥0∞) :
    Experiment.radius (law row) Prod.fst univ (orbit ι B) δ ≤
      Experiment.radius (law row) Prod.fst univ (orbit (ι ⊕ η) (B+Studies.diagGram N)) δ := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ η => X)).symm
  let extra := law row ((0:E η),N)
  let _ : IsProbabilityMeasure extra := inferInstanceAs (IsProbabilityMeasure (law row ((0:E η),N)))
  let sim := Kernel.deterministic e e.measurable ∘ₖ (Kernel.id ×ₖ Kernel.const (ι → X) extra)
  have he (p : E ι × Matrix ι κ ℝ) : sim ∘ₘ law row p = law row (extend p N) := by
    dsimp only [sim]
    rw [← Measure.comp_assoc,Measure.deterministic_comp_eq_map,← Measure.compProd_eq_comp_prod,Measure.compProd_const]
    exact (append_law row p N).map_eq
  let trim (z : E (ι ⊕ η) × ℝ≥0∞) := ((unpack z.1).1,z.2)
  have ht : Measurable trim := (measurable_fst.comp (measurable_unpack.comp measurable_fst)).prodMk measurable_snd
  apply sInf_le_sInf
  rintro r ⟨k,hk,hcov,hw⟩
  let _ := hk
  let _ := Kernel.IsMarkovKernel.map k ht
  have risk (p : E ι × Matrix ι κ ℝ) (c : ℝ≥0∞) :
      (((k.map trim) ∘ₖ sim) ∘ₘ law row p) (Experiment.failure p.1 c) ≤
      (k ∘ₘ law row (extend p N)) (Experiment.failure (extend p N).1 c) := by
    rw [← Measure.comp_assoc,he,← Measure.map_comp _ _ ht,
      Measure.map_apply ht (Experiment.measurable_failure _ _)]
    apply measure_mono
    intro z hz
    exact hz.imp (fun h => h.trans_le (trim_dist _ _)) id
  refine ⟨(k.map trim) ∘ₖ sim,inferInstance,fun p _ => (risk p ⊤).trans (hcov _ trivial),?_⟩
  intro p hp
  apply (risk p r).trans (hw _ ?_)
  exact (stack_gram p.2 N).trans (congrArg (·+Studies.diagGram N) hp)

/-- Any positive-semidefinite increment is realizable with as many padding
rows as there are diagnostics, including rank-deficient increments. -/
theorem radius_psd (row : ℝ → (κ → ℝ) → Measure X) [∀ t b, IsProbabilityMeasure (row t b)]
    (B Δ : Matrix κ κ ℝ) (hΔ : Δ.PosSemidef) (δ : ℝ≥0∞) :
    Experiment.radius (law row) Prod.fst univ (orbit ι B) δ ≤
      Experiment.radius (law row) Prod.fst univ (orbit (ι ⊕ κ) (B+Δ)) δ := by
  classical
  let N := CFC.sqrt Δ
  have hs : N.IsSymm := (CFC.sqrt_nonneg Δ).isSelfAdjoint.isHermitian.isSymm
  have hN : Studies.diagGram N=Δ := by
    rw [Studies.diagGram,hs.eq]
    exact CFC.sqrt_mul_sqrt_self Δ hΔ.nonneg
  simpa only [hN] using (radius_stack (ι := ι) row B N δ)

/-- The Gaussian observation in anchor and diagnostic coordinates with any
given row covariance. -/
def gaussianRow [DecidableEq κ] (G : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ)
    (θ : ℝ) (b : κ → ℝ) : Measure (E (Unit ⊕ κ)) :=
  multivariateGaussian (pack (WithLp.toLp 2 (fun _ : Unit => θ),WithLp.toLp 2 b)) G

instance [DecidableEq κ] (G : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ) (θ : ℝ) (b : κ → ℝ) :
    IsProbabilityMeasure (gaussianRow G θ b) := inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))

end
end ConfidenceBalls.OrbitPadding
