module

public import ConfidenceBalls.MultiGaussianFaceLoss
public import ConfidenceBalls.Experiment

/-! Independent Gaussian rows with a trusted mean and arbitrary
diagnostic means, and the measurable data-dependent reported ball. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

abbrev Data (σ ι : Type*) := σ→Option ι→ℝ
abbrev State (σ ι : Type*) [Fintype σ] := E σ × (σ→ι→ℝ)

def mean (θ : E σ) (b : σ→ι→ℝ) (r : σ) (j : Option ι) := j.elim (θ r) (b r)

def model (G : Full ι) (s : State σ ι) := observed G (mean s.1 s.2)

instance (G : Full ι) (s : State σ ι) : IsProbabilityMeasure (model G s) :=
  inferInstanceAs (IsProbabilityMeasure (observed G (mean s.1 s.2)))

def nominal (J : Finset ι) : Set (State σ ι) := {s | ∀ r j,j∈J→s.2 r j=0}

def coverage (F : Finset (Finset ι)) : Set (State σ ι) := {s | ∃ A∈F,s∈nominal A}

def shift (θ : E σ) (X : Data σ ι) (r : σ) (j : Option ι) := X r j+j.elim (θ r) (fun _=>0)

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
@[fun_prop] theorem measurable_shift (θ : E σ) : Measurable (@shift ι σ _ θ) := by
  apply Measurable.of_eval;intro r;apply Measurable.of_eval;intro j;unfold shift;fun_prop

omit [DecidableEq σ] in
theorem shifted_model (G : Full ι) (θ : E σ) (b : σ→ι→ℝ) :
    MeasurePreserving (shift θ) (observed G (mean 0 b)) (model G (θ,b)) := by
  refine ⟨measurable_shift θ,?_⟩
  rw [← (shift_rows G (mean 0 b)).map_eq,Measure.map_map (measurable_shift θ) (by fun_prop),model,
    ← (shift_rows G (mean θ b)).map_eq]
  congr 1;funext X r j
  cases j with
  | none => change 0+X r none+θ r=θ r+X r none;ring
  | some j => change b r j+X r (some j)+0=b r j+X r (some j);ring

def diagnostic (G : Full ι) (τ v p L : ℝ) (X : Data σ ι) := diag (proxy G τ v p (scaledGram L X))

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
@[fun_prop] theorem measurable_diagnostic (G : Full ι) (τ v p L : ℝ) :
    Measurable (diagnostic (σ := σ) G τ v p L) := by
  apply Measurable.of_eval;intro i;apply Measurable.of_eval;intro j
  change Measurable (fun X : Data σ ι=>p*(L⁻¹*scatter X (some i) (some j))+(τ-p*v)*G (some i) (some j))
  simp only [scatter_entry];fun_prop

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
theorem diagnostic_shift (G : Full ι) (τ v p L : ℝ) (s : E σ) (X : Data σ ι) :
    diagnostic G τ v p L (shift s X)=diagnostic G τ v p L X := by
  ext i j
  change p*(L⁻¹*scatter (shift s X) (some i) (some j))+(τ-p*v)*G (some i) (some j)=p*(L⁻¹*scatter X (some i) (some j))+(τ-p*v)*G (some i) (some j)
  simp only [scatter_entry,shift,Option.elim_some,add_zero]

omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] in
theorem estimate_shift (θ : E σ) (X : Data σ ι) (I : Finset ι) (w : I→ℝ) :
    estimate (shift θ X) I w = (fun r=>θ r)+estimate X I w := by
  funext r
  simp only [estimate,shift,Option.elim_none,Option.elim_some,add_zero,Pi.add_apply]
  ring

omit [DecidableEq ι] in
@[fun_prop] theorem measurable_retain (cut : ℝ) : Measurable (retain (ι := ι) cut) := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [mem_retain]
  exact measurableSet_setOfPred.mp (measurableSet_le (by fun_prop) measurable_const)

def localDiag (H : Matrix ι ι ℝ) (I : Finset ι) : Matrix I I ℝ := H.submatrix Subtype.val Subtype.val

omit [Fintype ι] [DecidableEq ι] in
@[fun_prop] theorem measurable_localDiag (I : Finset ι) : Measurable (fun H : Matrix ι ι ℝ=>localDiag H I) := by
  apply Measurable.of_eval;intro i;apply Measurable.of_eval;intro j
  change Measurable (fun H : Matrix ι ι ℝ=>H i.val j.val);fun_prop

def reportAt (G : Full ι) (τ v p L : ℝ) (I : Finset ι)
    (w : Matrix I I ℝ→(I→ℝ)) (R : Matrix I I ℝ→ℝ) (X : Data σ ι) : E σ × ℝ≥0∞ :=
  let H:=localDiag (diagnostic G τ v p L X) I
  (WithLp.toLp 2 (estimate X I (w H)),ENNReal.ofReal (√(L*R H/p)))

def report (G : Full ι) (τ v p L cut : ℝ)
    (w : (I : Finset ι)→Matrix I I ℝ→(I→ℝ)) (R : (I : Finset ι)→Matrix I I ℝ→ℝ)
    (X : Data σ ι) : E σ × ℝ≥0∞ :=
  let I:=retain cut (diagnostic G τ v p L X)
  reportAt G τ v p L I (w I) (R I) X

omit [DecidableEq ι] [DecidableEq σ] in
theorem measurable_report (G : Full ι) (τ v p L cut : ℝ)
    (w : (I : Finset ι)→Matrix I I ℝ→(I→ℝ)) (R : (I : Finset ι)→Matrix I I ℝ→ℝ)
    (hw : ∀I,Measurable (w I)) (hR : ∀I,Measurable (R I)) :
    Measurable (report (σ := σ) G τ v p L cut w R) := by
  let d:=diagnostic (σ := σ) G τ v p L
  have hd : Measurable d:=measurable_diagnostic _ _ _ _ _
  let f (z : Data σ ι × Finset ι):=reportAt G τ v p L z.2 (w z.2) (R z.2) z.1
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    intro I
    let H:=fun X : Data σ ι=>localDiag (d X) I
    have hm : Measurable H := (measurable_localDiag I).comp hd
    apply Measurable.prodMk
    · change Measurable (fun X : Data σ ι=>WithLp.toLp 2 (estimate X I (w I (H X))))
      apply (by fun_prop : Measurable (@WithLp.toLp 2 (σ→ℝ))).comp
      apply Measurable.of_eval;intro r
      change Measurable (fun X : Data σ ι=>X r none+∑j:I,X r (some j.val)*w I (H X) j)
      have hmm:= (hw I).comp hm
      fun_prop
    · change Measurable (fun X : Data σ ι=>ENNReal.ofReal (√(L*R I (H X)/p)))
      have hmm:=(hR I).comp hm
      fun_prop
  exact hf.comp (measurable_id.prodMk ((measurable_retain cut).comp hd))

end
end ConfidenceBalls.MultiFace
