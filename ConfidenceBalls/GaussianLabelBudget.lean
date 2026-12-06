module

public import ConfidenceBalls.GaussianLabelVotes
public import ConfidenceBalls.GaussianLabelSelection

/-! A fixed confidence allocation of one eighth preserves the limiting
radius. Exact nominal lengths are converted between the two confidence
units, and reliability faces are expressed as genuine rank-one means. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

def partBudget (L : ℝ) := ENNReal.ofReal ((1/8:ℝ)*exp (-L))
def adjusted (L : ℝ) := L+log 8

theorem adjusted_budget (L : ℝ) : SingleLower.ee (-adjusted L)=partBudget L := by
  unfold adjusted SingleLower.ee partBudget
  rw [neg_add,exp_add,exp_neg (log 8),exp_log (by norm_num : (0:ℝ)<8)]
  congr 1;ring

theorem adjusted_limits (L : ℕ→ℝ) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n=>adjusted (L n)) atTop atTop ∧
    Tendsto (fun n=>adjusted (L n)/L n) atTop (𝓝 1) ∧ Tendsto (fun n=>L n/adjusted (L n)) atTop (𝓝 1) := by
  have ha : Tendsto (fun n=>adjusted (L n)) atTop atTop:=tendsto_atTop_add_const_right _ _ hL
  have h0 : Tendsto (fun n=>(log (8:ℝ))/L n) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hL
  have hr : Tendsto (fun n=>adjusted (L n)/L n) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).add h0
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    rw [adjusted,add_div,div_self hn.ne']
  refine ⟨ha,hr,?_⟩
  simpa only [inv_div,inv_one] using hr.inv₀ one_ne_zero

theorem adjusted_dimension (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) :
    Tendsto (fun n=>(d n:ℝ)/adjusted (L n)) atTop (𝓝 τ) := by
  have hh:=hv.mul (adjusted_limits L hL).2.2
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  field_simp [hn.ne']

theorem gram_units {ρ : Type*} [Fintype ρ] {L J : ℝ} (hL : 0<L) (hJ : 0<J) (M : Matrix ρ (Fin 2) ℝ) :
    scaledGram J M=(L/J)•scaledGram L M := by
  unfold scaledGram;rw [smul_smul,show L/J*L⁻¹=J⁻¹ by field_simp]

theorem rank_face {ρ : Type*} (i : Fin 2) (M : Matrix ρ (Fin 2) ℝ) (h : ∀r j,j∈freeFace i→M r j=0) :
    rankMeans (fun r=>M r i) (registry i)=M := by
  ext r j;by_cases hj : j=i
  · subst j;simp [rankMeans,registry]
  · simp [rankMeans,registry,hj,h r j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)]

theorem square_rank_length {ρ : Type*} [Fintype ρ] {L b : ℝ} (hL : 0<L) (i : Fin 2) (M : Matrix ρ (Fin 2) ℝ)
    (h : scaledGram L M=spike b (registry i)) : GaussianNorm.normSq (fun r=>M r i)=L*b := by
  have hh:=congrArg (fun Z : RegistryGram=>Z i i) h
  change L⁻¹*scatter (fun r j=>M r j) i i=_ at hh
  rw [scatter_entry] at hh
  have he : spike b (registry i) i i=b:=by simp [spike,vecMulVec_apply,registry]
  rw [he] at hh
  have hz:=congrArg (L*·) hh
  simpa only [← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul,GaussianNorm.normSq,← sq] using hz

theorem low_budget_ball (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef) (F : Finset (Finset (Fin 2))) :
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (E (Fin (d n))), (∀n,IsMarkovKernel (k n)) ∧
      (∀n,Experiment.valid (model G) Prod.fst (k n) (coverage F) ⊤ (partBudget (L n))) ∧
      ∀ A∈F, ∀ (Bs : ℕ→RegistryGram) (B : RegistryGram), Tendsto Bs atTop (𝓝 B) → ∀ ε>0, ∀ᶠ n in atTop,
        Experiment.valid (model G) Prod.fst (k n) (nominal A ∩ Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) (Bs n))
          (ENNReal.ofReal (√(L n*(labelValue FactorIndex G F A τ B+ε)))) (partBudget (L n)) := by
  obtain ⟨hJ,hup,hdown⟩:=adjusted_limits L hL
  let J n:=adjusted (L n)
  obtain ⟨k,hk,hcov,hwidth⟩:=common_label_upper d J hτ hJ (adjusted_dimension d L hL hv) hG F
  refine ⟨k,hk,fun n=>adjusted_budget (L n) ▸ hcov n,?_⟩
  intro A hA Bs B hb ε hε
  let V:=labelValue FactorIndex G F A τ B
  have hscale : Tendsto (fun n=>(L n/J n)•Bs n) atTop (𝓝 B):=by simpa only [one_smul] using hdown.smul hb
  have hw:=hwidth A hA _ B hscale (ε/2) (half_pos hε)
  have hc : Tendsto (fun n=>J n/L n*(V+ε/2)) atTop (𝓝 (V+ε/2)):=by
    simpa only [one_mul] using hup.mul_const (V+ε/2)
  filter_upwards [hw,hL.eventually_gt_atTop 0,hJ.eventually_gt_atTop 0,hc.eventually (gt_mem_nhds (show V+ε/2<V+ε by linarith))]
    with n hn hl hj hgap
  rw [← adjusted_budget (L n)]
  apply Experiment.valid_mono hn
  · rintro ⟨θ,M⟩ ⟨hM,hs⟩
    refine ⟨hM,?_⟩
    change scaledGram (J n) M=_
    exact (gram_units hl hj M).trans (congrArg ((L n/J n)•·) hs)
  · apply ENNReal.ofReal_le_ofReal (sqrt_le_sqrt ?_)
    change J n*(V+ε/2)≤L n*(V+ε)
    have h':=mul_le_mul_of_nonneg_left hgap.le hl.le
    have he : L n*(J n/L n*(V+ε/2))=J n*(V+ε/2):=by field_simp
    rwa [he] at h'

end
end ConfidenceBalls.Contact
