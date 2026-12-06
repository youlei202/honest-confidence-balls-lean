module

public import ConfidenceBalls.ContactWindowLowerFactors
public import ConfidenceBalls.GaussianLabelMinimax

/-! Any honest randomized ball of a prescribed width yields one
diagnostic rule. Its width is small on the true sphere and its miss
probability is small under every physically supported Gaussian prior on
either of the free columns. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian MultiFace TraceGaussian TraceExperiment LabelReflection
open scoped ENNReal Topology

noncomputable section

private theorem rank_orbit {d : ℕ} {L b : ℝ} (hL : 0<L) (e : Fin 2→ℝ) (u : Fin d→ℝ)
    (hu : GaussianNorm.normSq u=L*b) : rankMeans u e∈physicalOrbit (Fin d) L (spike b e) := by
  change scaledGram L (rankMeans u e)=spike b e
  ext i j
  change L⁻¹*scatter (rankMeans u e) i j=b*(e i*e j)
  rw [scatter_entry (fun r k=>rankMeans u e r k) i j]
  have h (r : Fin d) : rankMeans u e r i*rankMeans u e r j=(u r)^2*(e i*e j):=by simp only [rankMeans,Pi.smul_apply,smul_eq_mul];ring
  simp only [h,←Finset.sum_mul]
  change L⁻¹*(GaussianNorm.normSq u*(e i*e j))=_
  rw [hu];field_simp

theorem physical_window_rule {d : ℕ} [NeZero d] {L b r : ℝ} (hL : 0<L) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2)
    (hfe : Experiment.feasible (model (σ:=Fin d) G) Prod.fst (coverage (twoFaces i j))
      (nominal (freeFace i) ∩ Prod.snd ⁻¹' physicalOrbit (Fin d) L (spike b (registry i))) (ENNReal.ofReal r) (SingleLower.ee (-L))) :
    ∃ k : Experiment.Rule (Matrix (Fin d) (Fin 2) ℝ) (E (Fin d)), IsMarkovKernel k ∧
      (∀u:Fin d→ℝ,GaussianNorm.normSq u=L*b→(∫⁻X,wideAt k (ENNReal.ofReal r) X ∂observed (MultiFace.diag G) (rankMeans u (registry i)))≤SingleLower.ee (log 3-L)) ∧
      (∀f:Fin 2,f=i∨f=j→∀q≥0,(∫⁻X,failAt k ⊤ (anchorData X) ∂rows (Fin d) (pullStudy (fullPrior G f q)))≤SingleLower.ee (log 3-L)) := by
  let U:=unionClean (Fin d) (twoFaces i j)
  let N:=physicalOrbit (Fin d) L (spike b (registry i))
  have hi : freeFace i∈twoFaces i j:=Finset.mem_insert_self _ _
  have hn : N⊆U:=fun m hm=>⟨freeFace i,hi,physical_reliable hL _ (spike_clean i b) hm⟩
  have hu : U.Nonempty:=⟨0,freeFace i,hi,fun _ _ _=>rfl⟩
  rw [shell_domain hL (freeFace i) (spike_clean i b)] at hfe
  have h' := anchor_feasible hG.posSemidef U N hfe
  obtain ⟨k,hk,hmiss,hwide⟩:=anchor_offset (hG.submatrix (studyIndex _).injective).posSemidef U N hu hn
    (by exact ENNReal.ofReal_pos.mpr (exp_pos (-L))) h'
  let _:=hk
  have he : 2*SingleLower.ee (-L)+SingleLower.ee (-L)=SingleLower.ee (log 3-L):=by
    rw [sub_eq_add_neg,SingleLower.ee_add,show SingleLower.ee (log 3)=3 by unfold SingleLower.ee;rw [exp_log (by norm_num : (0:ℝ)<3)];norm_num];ring
  refine ⟨k,hk,fun u hu=>(hwide _ (rank_orbit hL _ u hu)).trans_eq he,?_⟩
  intro f hf q hq
  let e:=fun a=>fullAxis f (studyIndex (Fin 2) a)
  have heq : pullStudy (fullPrior G f q)=pullStudy G+spike q e:=by ext x y;rfl
  rw [heq]
  apply supported_prior_test (hG.submatrix (studyIndex _).injective).posSemidef hq e _ ((measurable_failAt k _).comp measurable_anchorData)
  intro u
  apply (hmiss (rankMeans u e) _ _).trans_eq he
  · intro r;change u r*(fullAxis f none)=0;simp [fullAxis]
  · have hf' : freeFace f∈twoFaces i j:=by rcases hf with rfl|rfl;exact hi;exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    refine ⟨_,hf',?_⟩
    intro r a ha
    have hab: a≠f:=(Finset.mem_erase.mp ha).1
    change u r*fullAxis f (some a)=0
    simp [fullAxis,hab]

end
end ConfidenceBalls.Contact
