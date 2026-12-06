module

public import ConfidenceBalls.MultiGaussianFaceScale

/-! The facewise sharp upper bound in the manuscript's original units. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem paper_faces_precision {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι))
    (h₀ : ℕ) (hk : Fintype.card (Option ι)≤h₀) (m : ℕ→ℕ) (L N : ℕ→ℝ) {τ cut : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(m n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    (hs : ∀j,safeCut τ (G (some j) (some j)) cut) :
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (h₀+m n)) ι) (E (Fin (h₀+m n))),
      (∀n,IsMarkovKernel (k n)) ∧ ∀ ε>0, ∀ᶠ n in atTop,
        Experiment.valid (model ((N n)⁻¹ • G)) Prod.fst (k n) (coverage F) ⊤ (ENNReal.ofReal (exp (-L n))) ∧
        ∀ J : Finset ι, (∃ A∈F,A⊆J) → Experiment.valid (model ((N n)⁻¹ • G)) Prod.fst (k n) (nominal J)
          (ENNReal.ofReal (√(L n*(sharp G F J τ cut+ε)/(N n)))) (ENNReal.ofReal (exp (-L n))) := by
  obtain ⟨K,hK,hw⟩:=paper_faces_upper hG F h₀ hk m L hτ hL hv hs
  let c (n : ℕ):=√((N n)⁻¹)
  have hc n : 0<c n := sqrt_pos.mpr (inv_pos.mpr (hN n))
  have hsquare n : (c n)^2=(N n)⁻¹ := sq_sqrt (inv_nonneg.mpr (hN n).le)
  refine ⟨fun n=>scaledKernel (c n) (K n),fun n=>by let _:=hK n;infer_instance,?_⟩
  intro ε hε
  filter_upwards [hw ε hε] with n hh
  have hcov:= scale_valid hG.posSemidef (hc n) (K n) (coverage F) _ _
    (by rintro s ⟨A,hA,hS⟩;exact ⟨A,hA,scale_nominal _ A s hS⟩) hh.1
  rw [hsquare,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (hc n))] at hcov
  refine ⟨hcov,?_⟩
  intro J hJ
  have hwidth:= scale_valid hG.posSemidef (hc n) (K n) (nominal J) _ _ (scale_nominal _ J) (hh.2 J hJ)
  rw [hsquare,← ENNReal.ofReal_mul (hc n).le] at hwidth
  have he : c n*√(L n*(sharp G F J τ cut+ε))=√(L n*(sharp G F J τ cut+ε)/(N n)) := by
    rw [div_eq_inv_mul,sqrt_mul (inv_nonneg.mpr (hN n).le)]
  rwa [he] at hwidth

end
end ConfidenceBalls.MultiFace
