module

public import ConfidenceBalls.MultiGaussianFacePrecision

/-! Transforming the original study observations to the trusted study
and differences from it preserves all true labels and the full model. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq κ] [DecidableEq σ]

theorem linear_observed_row (A : Matrix κ ι ℝ) {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (m : ι→ℝ) :
    MeasurePreserving (fun x : ι→ℝ=>A*ᵥx) (observedRow m G) (observedRow (A*ᵥm) (A*G*Aᵀ)) := by
  have hh:=linear_image A hG (WithLp.toLp 2 m)
  refine ⟨by fun_prop,?_⟩
  rw [observedRow,observedRow,Measure.map_map (by fun_prop) (by fun_prop)]
  change _=(multivariateGaussian (mat A (WithLp.toLp 2 m)) (A*G*Aᵀ)).map WithLp.ofLp
  rw [← hh.map_eq,Measure.map_map (by fun_prop) hh.measurable];rfl

omit [DecidableEq σ] in
theorem linear_observed (A : Matrix κ ι ℝ) {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (M : σ→ι→ℝ) :
    MeasurePreserving (color A) (observed G M) (observed (A*G*Aᵀ) (color A M)) :=
  measurePreserving_pi _ _ (fun r=>linear_observed_row A hG (M r))

def delta (ι : Type*) [DecidableEq ι] : Full ι
  | none,none=>1
  | none,some _=>0
  | some _,none=> -1
  | some i,some j=>if i=j then 1 else 0

def diffVec (x : Option ι→ℝ) (i : Option ι) := i.elim (x none) (fun j=>x (some j)-x none)

theorem delta_action (x : Option ι→ℝ) : delta ι*ᵥx=diffVec x := by
  funext i
  cases i with
  | none=>simp [Matrix.mulVec,dotProduct,Fintype.sum_option,delta,diffVec]
  | some j=>simp [Matrix.mulVec,dotProduct,Fintype.sum_option,delta,diffVec];ring

theorem delta_injective : Function.Injective (delta ι).vecMul := by
  apply Matrix.vecMul_injective_of_isUnit
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  rw [delta_action,delta_action] at he
  have h0 : x none=y none := congrFun he none
  funext i;cases i with
  | none=>exact h0
  | some j=>have h : x (some j)-x none=y (some j)-y none := congrFun he (some j);linarith

def diffCov (G : Full ι) := delta ι*G*(delta ι)ᵀ

def rawMean (θ : E σ) (b : σ→ι→ℝ) (r : σ) (i : Option ι) := θ r+i.elim 0 (b r)

def original (G : Full ι) (s : State σ ι) := observed G (rawMean s.1 s.2)

omit [DecidableEq σ] in
theorem difference_model {G : Full ι} (hG : G.PosSemidef) (s : State σ ι) :
    MeasurePreserving (color (delta ι)) (original G s) (model (diffCov G) s) := by
  have he : color (delta ι) (rawMean s.1 s.2)=mean s.1 s.2 := by
    funext r
    rw [color,delta_action];funext i;cases i <;>simp [rawMean,diffVec,mean]
  have hh:=linear_observed (delta ι) hG (rawMean s.1 s.2)
  rwa [he] at hh

omit [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq κ] [DecidableEq σ] in
@[fun_prop] theorem measurable_color (A : Matrix κ ι ℝ) : Measurable (color (ρ := σ) A) := by
  unfold color Matrix.mulVec dotProduct;fun_prop

def originalRule (K : Experiment.Rule (Data σ ι) (E σ)) :=
  K.comap (color (delta ι)) (measurable_color _)

instance (K : Experiment.Rule (Data σ ι) (E σ)) [IsMarkovKernel K] : IsMarkovKernel (originalRule K) :=
  inferInstanceAs (IsMarkovKernel (Kernel.comap _ _ _))

omit [DecidableEq σ] in
theorem original_valid {G : Full ι} (hG : G.PosSemidef) (K : Experiment.Rule (Data σ ι) (E σ))
    (A : Set (State σ ι)) (r δ : ℝ≥0∞) (h : Experiment.valid (model (diffCov G)) Prod.fst K A r δ) :
    Experiment.valid (original G) Prod.fst (originalRule K) A r δ := by
  intro s hs
  have hh:=h s hs
  have hm:=difference_model hG s
  rw [← hm.map_eq,Measure.bind_apply (Experiment.measurable_failure _ _) K.aemeasurable,
    lintegral_map (K.measurable_coe (Experiment.measurable_failure _ _)) hm.measurable] at hh
  rw [Measure.bind_apply (Experiment.measurable_failure _ _) (originalRule K).aemeasurable]
  exact hh

theorem paper_faces_original {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι))
    (h₀ : ℕ) (hk : Fintype.card (Option ι)≤h₀) (m : ℕ→ℕ) (L N : ℕ→ℝ) {τ cut : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(m n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    (hs : ∀j,safeCut τ (diffCov G (some j) (some j)) cut) :
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (h₀+m n)) ι) (E (Fin (h₀+m n))),
      (∀n,IsMarkovKernel (k n)) ∧ ∀ ε>0, ∀ᶠ n in atTop,
        Experiment.valid (original ((N n)⁻¹ • G)) Prod.fst (k n) (coverage F) ⊤ (ENNReal.ofReal (exp (-L n))) ∧
        ∀ J : Finset ι, (∃ A∈F,A⊆J) → Experiment.valid (original ((N n)⁻¹ • G)) Prod.fst (k n) (nominal J)
          (ENNReal.ofReal (√(L n*(sharp (diffCov G) F J τ cut+ε)/(N n)))) (ENNReal.ofReal (exp (-L n))) := by
  obtain ⟨K,hK,hw⟩:=paper_faces_precision (congruence_posDef hG (delta_injective (ι := ι))) F h₀ hk m L N hτ hL hv hN hs
  refine ⟨fun n=>originalRule (K n),fun n=>by let _:=hK n;infer_instance,?_⟩
  intro ε hε
  filter_upwards [hw ε hε] with n hh
  have he : diffCov ((N n)⁻¹ • G)=(N n)⁻¹ • diffCov G := by rw [diffCov,Matrix.mul_smul,Matrix.smul_mul];rfl
  have hp := hG.posSemidef.smul (inv_nonneg.mpr (hN n).le)
  refine ⟨original_valid hp _ _ _ _ (he.symm ▸ hh.1),fun J hJ=>original_valid hp _ _ _ _ (he.symm ▸ hh.2 J hJ)⟩

end
end ConfidenceBalls.MultiFace
