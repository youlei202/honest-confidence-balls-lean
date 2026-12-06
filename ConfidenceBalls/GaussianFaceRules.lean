module

public import ConfidenceBalls.GaussianFaceMinimax

/-! One rule for every nominal face at arbitrary physical dimension. The
paper's upper root at cost three implies the scalar deletion condition. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem paper_cut {τ g cut : ℝ} (hτ : 0<τ) (hg : 0<g)
    (hcut : Radial.upperRadius τ 0 3*g≤cut) : safeCut τ g cut := by
  let v:=Radial.upperParam τ 0 3
  have hv:=Radial.upper_spec hτ (k := 0) le_rfl (u := 3) (by norm_num)
  change 1<v ∧ Radial.energy τ 0 v=2*3 at hv
  have he : Radial.upperRadius τ 0 3=τ*v := by simp [Radial.upperRadius,Radial.radiusAt,v]
  have hroot : τ*g<τ*v*g := by nlinarith [mul_pos (mul_pos hτ hg) (sub_pos.mpr hv.1)]
  have hr : (τ*v*g/g-τ-τ*log (τ*v*g/(τ*g)))/2=3 := by
    rw [mul_div_cancel_right₀ _ hg.ne',show τ*v*g/(τ*g)=v by field_simp]
    have h:=hv.2
    simp only [Radial.energy,zero_mul,add_zero] at h
    linarith
  obtain ⟨u,hu,hs⟩:=safe_of_chi_cost hτ hg hroot (hr.ge.trans' (by norm_num))
  rw [he] at hcut
  refine ⟨u,hu,hs.trans (add_le_add_right ?_ _)⟩
  exact mul_le_mul_of_nonneg_left hcut (sub_nonneg.mpr (inv_anti₀ hg hu.le))

theorem common_original_rule (d : ℕ→ℕ) (L N : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) {cut : ℝ}
    (hs : ∀j,safeCut τ (diffCov G (some j) (some j)) cut) :
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) ι) (E (Fin (d n))),
      (∀n,IsMarkovKernel (k n)) ∧ ∀ ε>0, ∀ᶠ n in atTop,
        Experiment.valid (original ((N n)⁻¹•G)) Prod.fst (k n) (coverage F) ⊤ (SingleLower.ee (-L n)) ∧
        ∀ J : Finset ι, (∃A∈F,A⊆J) → Experiment.valid (original ((N n)⁻¹•G)) Prod.fst (k n) (nominal J)
          (ENNReal.ofReal (√(L n*(sharp (diffCov G) F J τ cut+ε)/(N n)))) (SingleLower.ee (-L n)) := by
  classical
  let b:=Fintype.card (Option ι)
  obtain ⟨he,hv'⟩:=tail_dimension d L hτ hL hv b
  obtain ⟨K,hK,h⟩:=paper_faces_original hG F b le_rfl (fun n=>d n-b) L N hτ hL hv' hN hs
  let Rule (q : ℕ):=Experiment.Rule (Data (Fin q) ι) (E (Fin q))
  let ok (n q : ℕ) (k : Rule q) (ε : ℝ) :=
    Experiment.valid (original ((N n)⁻¹•G)) Prod.fst k (coverage F) ⊤ (SingleLower.ee (-L n)) ∧
    ∀ J : Finset ι, (∃A∈F,A⊆J) → Experiment.valid (original ((N n)⁻¹•G)) Prod.fst k (nominal J)
      (ENNReal.ofReal (√(L n*(sharp (diffCov G) F J τ cut+ε)/(N n)))) (SingleLower.ee (-L n))
  have lift (n q q' : ℕ) (k : Rule q) (hk : IsMarkovKernel k) :
      ∃ k' : Rule q', IsMarkovKernel k' ∧ (q=q' → ∀ε,ok n q k ε → ok n q' k' ε) := by
    by_cases hqq : q=q'
    · subst q';exact ⟨k,hk,fun _ _ h=>h⟩
    · exact ⟨Kernel.deterministic (fun _=>(0,⊤)) measurable_const,inferInstance,fun h=>(hqq h).elim⟩
  choose k hk hh using fun n=>lift n (b+(d n-b)) (d n) (K n) (hK n)
  refine ⟨k,hk,fun ε hε=>?_⟩
  filter_upwards [he,h ε hε] with n heq ho
  exact hh n heq ε ho

end
end ConfidenceBalls.MultiFace
