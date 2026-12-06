module

public import ConfidenceBalls.RawRegistryJointRule

/-! A reference procedure for one designated design can be used
honestly in a larger covariance family. The Gaussian comparison keeps
the mean and the exact physical shell fixed even inside a moving window. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

abbrev ReferenceBand := Bool×{b : ℝ // 0≤b}×ℝ≥0∞

def referenceDomain {d : ℕ} (p : StudyDesign d) (N L l : ℝ) (i j : Fin 2) (Γ : Full (Fin 2))
    (K : Experiment.Rule (Data (Fin d) (Fin 2)) (V d)) (g : ReferenceBand) : Set (State (Fin d) (Fin 2)) := by
  classical
  let S:=rawShell d N L (LabelSelection.selected g.1 i j) g.2.1.val
  exact if block p=Γ ∧ Experiment.valid (original (N⁻¹•Γ)) Prod.fst K S g.2.2 (SingleLower.ee (-l)) then S else ∅

theorem reference_mem {d : ℕ} (p : StudyDesign d) (N L l : ℝ) (i j : Fin 2) (Γ : Full (Fin 2))
    (K : Experiment.Rule (Data (Fin d) (Fin 2)) (V d)) (g : ReferenceBand) :
    referenceDomain p N L l i j Γ K g⊆coverage (twoFaces i j) := by
  intro t ht
  classical
  dsimp only [referenceDomain] at ht
  split_ifs at ht
  · exact face_member i j g.1 ht.1
  · exact ht.elim

theorem shape_valid {d n : ℕ} (hn : 0<n) (p q : StudyDesign d) (hp : (block p).PosSemidef)
    {D L η : ℝ} (hD : 0≤D) (hL : 0<L) (hd : ((d*3:ℕ):ℝ)≤D*L) (hη : 0≤η) (hη' : η≤1/2) (hrel : RelativeShape p.factor q.factor η)
    (K : Experiment.Rule (Data (Fin d) (Fin 2)) (V d)) [IsMarkovKernel K] (S : Set (State (Fin d) (Fin 2))) (r δ₀ δ : ℝ≥0∞)
    (hbudget : ENNReal.ofReal (exp (shapeCost D*L*η))*δ₀+ENNReal.ofReal (exp (2*((d*3:ℕ):ℝ)*η-5*L))≤δ)
    (href : Experiment.valid (original ((n:ℝ)⁻¹•block p)) Prod.fst K S r δ₀) :
    Experiment.valid (fun t=>physicalReference (meanVector t) q.factor.toContinuousLinearMap n) Prod.fst (vectorRule K) S r δ := by
  intro t ht
  let P:=physicalReference (meanVector t) q.factor.toContinuousLinearMap n
  let Q:=physicalReference (meanVector t) p.factor.toContinuousLinearMap n
  let _ : IsProbabilityMeasure P:=(Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let _ : IsProbabilityMeasure Q:=(Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let event:=Experiment.failure t.1 r
  have he : MeasurableSet event:=Experiment.measurable_failure _ _
  have fit (Z : Set (V (d*3))) (hz : MeasurableSet Z) : P Z≤ENNReal.ofReal (exp (shapeCost D*L*η))*Q Z+ENNReal.ofReal (exp (2*((d*3:ℕ):ℝ)*η-5*L)):=
    compare_factor_reference hrel hD hL hd hη hη' _ _ hz
  have hv:=vector_valid hn p hp K S r δ₀ href t ht
  change (vectorRule K ∘ₘ Q) event≤δ₀ at hv
  change (vectorRule K ∘ₘ P) event≤δ
  rw [Measure.bind_apply he (vectorRule K).aemeasurable] at hv ⊢
  exact (compare_bounded_test P Q fit _ ((vectorRule K).measurable_coe he) (fun _=>prob_le_one)).trans
    ((add_le_add_left (mul_le_mul_right hv _) _).trans hbudget)

theorem extra_budget {d : ℕ} {D L η l : ℝ} (h₁ : shapeCost D*L*η≤log 2) (h₂ : 2*((d*3:ℕ):ℝ)*η-5*L≤ -l-log 2) :
    ENNReal.ofReal (exp (shapeCost D*L*η))*SingleLower.ee (-adjusted l)+ENNReal.ofReal (exp (2*((d*3:ℕ):ℝ)*η-5*L))≤SingleLower.ee (-l) := by
  rw [adjusted_budget,partBudget,SingleLower.ee,←ENNReal.ofReal_mul (exp_pos _).le,←ENNReal.ofReal_add (by positivity) (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have h₃:=exp_le_exp.mpr h₁;rw [exp_log (by norm_num : (0:ℝ)<2)] at h₃
  have h₄:=exp_le_exp.mpr h₂;rw [exp_sub (-l) (log 2),exp_log (by norm_num : (0:ℝ)<2)] at h₄
  have h₅:=mul_le_mul_of_nonneg_right h₃ (show 0≤(1/8:ℝ)*exp (-l) by positivity)
  linarith only [h₄,h₅,exp_pos (-l)]

theorem fitted_reference {d n : ℕ} (hn : 0<n) (family : Set (StudyDesign d)) (L l η : ℝ) (i j : Fin 2)
    (Γ : Full (Fin 2)) (hΓ : Γ.PosDef) (K : Experiment.Rule (Data (Fin d) (Fin 2)) (V d)) [IsMarkovKernel K]
    (hcov : Experiment.valid (original ((n:ℝ)⁻¹•Γ)) Prod.fst K (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-adjusted l)))
    {D : ℝ} (hD : 0≤D) (hl : 0<L) (hd : ((d*3:ℕ):ℝ)≤D*L) (hs : |η|≤1/2)
    (h₁ : shapeCost D*L*|η|≤log 2) (h₂ : 2*((d*3:ℕ):ℝ)*|η|-5*L≤ -l-log 2) :
    GaussianBands family n meanVector Prod.fst (coverage (twoFaces i j))
      (fun p=>referenceDomain p.val (n:ℝ) L (adjusted l) i j Γ K) (fun _ g=>g.2.2) η l := by
  classical
  intro q
  by_cases near : ∃p : family,block p.val=Γ ∧ RelativeShape p.val.factor q.val.factor η
  · obtain ⟨p,hp,hrel⟩:=near
    have transfer (A : Set (State (Fin d) (Fin 2))) (r : ℝ≥0∞)
        (hh : Experiment.valid (original ((n:ℝ)⁻¹•Γ)) Prod.fst K A r (SingleLower.ee (-adjusted l))) :
        Experiment.valid (fun t=>physicalReference (meanVector t) q.val.factor.toContinuousLinearMap n) Prod.fst (vectorRule K) A r (SingleLower.ee (-l)) := by
      apply shape_valid hn p.val q.val (hp ▸ hΓ.posSemidef) hD hl hd (abs_nonneg _) hs (relative_abs hrel) K A r (SingleLower.ee (-adjusted l)) _ (extra_budget h₁ h₂)
      rwa [hp]
    refine ⟨vectorRule K,inferInstance,transfer _ _ hcov,?_⟩
    intro w _ g
    dsimp only [referenceDomain]
    split_ifs with h
    · exact transfer _ _ h.2
    · exact fun _ hh=>hh.elim
  · let k : Experiment.Rule (V (d*3)) (V d):=Kernel.deterministic (fun _=>(0,⊤)) measurable_const
    refine ⟨k,inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _)),?_,?_⟩
    · intro t _
      change (Kernel.deterministic _ _ ∘ₘ _) (Experiment.failure t.1 ⊤)≤_
      rw [Measure.deterministic_comp_eq_map,Measure.map_apply measurable_const (Experiment.measurable_failure _ _)]
      have hem : (fun _ : V (d*3)=>(0,⊤)) ⁻¹' Experiment.failure t.1 ⊤=∅:=by ext x;simp [Experiment.failure]
      rw [hem,measure_empty];exact bot_le
    · intro p hrel g t ht
      dsimp only [referenceDomain] at ht
      split_ifs at ht with h
      · exact (near ⟨p,h.1,hrel⟩).elim
      · exact ht.elim

end
end ConfidenceBalls.Raw.Registry
