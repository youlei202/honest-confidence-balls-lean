module

public import ConfidenceBalls.RawRegistryOracleCompact

/-! Standardized difference scores of the original fitted Gaussian
experiment, with the exact noncentrality in physical bias units. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def standardData {d : ℕ} (n : ℕ) (x : V (d*3)) : Data (Fin d) (Fin 2):=√(n:ℝ)•color (delta (Fin 2)) (decode x)

@[fun_prop] theorem measurable_standardData {d : ℕ} (n : ℕ) : Measurable (@standardData d n):=by unfold standardData;fun_prop

theorem standard_law {d n : ℕ} (hn : 0<n) (p : StudyDesign d) (hp : (block p).PosSemidef) (s : State (Fin d) (Fin 2)) :
    MeasurePreserving (standardData n) (physicalReference (meanVector s) p.factor.toContinuousLinearMap n)
      (model (diffCov (block p)) (scaledState (√(n:ℝ)) s)) := by
  let G:=diffCov ((n:ℝ)⁻¹•block p)
  have hcov : ((n:ℝ)⁻¹•block p).PosSemidef:=hp.smul (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hg : G.PosSemidef:=cov_image (delta _) hcov
  have H:=(scale_model hg s (√(n:ℝ))).comp ((difference_model hcov s).comp (physical_decode hn p hp s))
  have nn : (n:ℝ)≠0:=by exact_mod_cast hn.ne'
  have he : (√(n:ℝ))^2•G=diffCov (block p):=by
    dsimp only [G];rw [sq_sqrt (Nat.cast_nonneg n),diff_precision _ (by exact_mod_cast hn),sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg n)),smul_smul,mul_inv_cancel₀ nn,one_smul]
  rw [he] at H
  exact H

theorem standard_length {d n : ℕ} (hn : 0<n) {L b : ℝ} (hl : 0<L) (i : Fin 2) (s : State (Fin d) (Fin 2))
    (hs : s∈rawShell d (n:ℝ) L i b) :
    GaussianNorm.normSq (fun r=>(scaledState (√(n:ℝ)) s).2 r i)=L*b := by
  have ht:=((raw_shell_iff d (by exact_mod_cast hn : 0<(n:ℝ)) hl i b s).mp hs).2
  have he : GaussianNorm.normSq (fun r=>(scaledState (√(n:ℝ)) s).2 r i)=(n:ℝ)*GaussianNorm.normSq (fun r=>s.2 r i):=by
    simp only [GaussianNorm.normSq,scaledState,Pi.smul_apply,smul_eq_mul,mul_pow,sq_sqrt (Nat.cast_nonneg n),Finset.mul_sum]
  rw [he,mul_comm L b]
  exact (div_eq_iff hl.ne').mp ht

def physicalScore {d : ℕ} (n : ℕ) (A : DiagnosticMatrix) := (differenceScore (ρ:=Fin d) A) ∘ standardData n

@[fun_prop] theorem measurable_physicalScore {d : ℕ} (n : ℕ) (A : DiagnosticMatrix) : Measurable (@physicalScore d n A):=
  (measurable_differenceScore _).comp (measurable_standardData _)

theorem physical_score {d n : ℕ} (hn : 0<n) (p : StudyDesign d) (hp : (block p).PosSemidef) (s : State (Fin d) (Fin 2))
    (A : DiagnosticMatrix) {Z : Set ℝ} (hZ : MeasurableSet Z) :
    physicalReference (meanVector s) p.factor.toContinuousLinearMap n (physicalScore n A ⁻¹' Z)=
      ENNReal.ofReal ((scoreLaw (MultiFace.diag (diffCov (block p))) A (scaledState (√(n:ℝ)) s).2).real Z) := by
  have hG : (diffCov (block p)).PosSemidef:=cov_image (delta _) hp
  have hm:=standard_law hn p hp s
  rw [physicalScore,preimage_comp,hm.measure_preimage ((measurable_differenceScore _ hZ).nullMeasurableSet)]
  let v:=scaledState (√(n:ℝ)) s
  have hlaw:=difference_score_law hG A v.1 v.2
  change (model (diffCov (block p)) v) (differenceScore A ⁻¹' Z)=ENNReal.ofReal ((scoreLaw (MultiFace.diag (diffCov (block p))) A v.2).real Z)
  rw [← hlaw]
  have hprob : IsProbabilityMeasure ((model (diffCov (block p)) v).map (differenceScore A)):=
    (Measure.isProbabilityMeasure_map_iff (measurable_differenceScore _).aemeasurable).mpr inferInstance
  rw [ofReal_measureReal (measure_ne_top _ _),Measure.map_apply (measurable_differenceScore _) hZ]

def fittedVote {d n : ℕ} (family : Set (StudyDesign d)) (q : family) (L l τ η D : ℝ) (i j : Fin 2) : Prop :=
  ∃ V : Set (V (d*3)),MeasurableSet V ∧
    (∀s∈nominal (freeFace j),physicalReference (meanVector s) q.val.factor.toContinuousLinearMap n V≤SingleLower.ee (-l)) ∧
    ∀p : family,RelativeShape p.val.factor q.val.factor η→∀b≥0,
      |(d:ℝ)-τ*L|+L*|b-threshold (block p.val) τ i j|≤D→∀s∈rawShell d (n:ℝ) L i b,
        physicalReference (meanVector s) q.val.factor.toContinuousLinearMap n Vᶜ≤SingleLower.ee (-l)

theorem vote_of_tails {d n : ℕ} (hn : 0<n) (family : Set (StudyDesign d)) (q : family) (hq : (block q.val).PosSemidef)
    {L l τ η D H : ℝ} (hL : 0<L) (i j : Fin 2) (A : DiagnosticMatrix)
    (hf : ∀u : Fin d→ℝ,(scoreLaw (MultiFace.diag (diffCov (block q.val))) A (rankMeans u (registry j))).real (Iic H)≤exp (-l))
    (hw : ∀p : family,RelativeShape p.val.factor q.val.factor η→∀b≥0,|(d:ℝ)-τ*L|+L*|b-threshold (block p.val) τ i j|≤D→
      ∀u : Fin d→ℝ,GaussianNorm.normSq u=L*b→(scoreLaw (MultiFace.diag (diffCov (block q.val))) A (rankMeans u (registry i))).real (Ioi H)≤exp (-l)) :
    fittedVote (n:=n) family q L l τ η D i j := by
  let U:=@physicalScore d n A ⁻¹' Iic H
  refine ⟨U,measurable_physicalScore _ _ measurableSet_Iic,?_,?_⟩
  · intro s hs
    let x:=scaledState (√(n:ℝ)) s
    have hh:=hf (fun r=>x.2 r j)
    rw [rank_face j x.2 (scale_nominal _ _ s hs)] at hh
    exact (physical_score hn q.val hq s A measurableSet_Iic).trans_le (ENNReal.ofReal_le_ofReal hh)
  · intro p hrel b hb hgap s hs
    let x:=scaledState (√(n:ℝ)) s
    have hh:=hw p hrel b hb hgap (fun r=>x.2 r i) (standard_length hn hL i s hs)
    rw [rank_face i x.2 (scale_nominal _ _ s hs.1)] at hh
    have he : Uᶜ=physicalScore n A ⁻¹' Ioi H:=by rw [←compl_Iic];rfl
    rw [he]
    exact (physical_score hn q.val hq s A measurableSet_Ioi).trans_le (ENNReal.ofReal_le_ofReal hh)

end
end ConfidenceBalls.Raw.Registry
