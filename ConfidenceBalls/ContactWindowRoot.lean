module

public import ConfidenceBalls.ContactWindowShift

/-! The touching diagnostic at a varying testing exponent is the
unit-budget touching diagnostic at a rescaled dimension ratio. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

def budgetBias (v : ℝ) (G : DiagnosticMatrix) (i j : Fin 2) (s : ℝ):=s*squaredContact (v/s) G i j

theorem testing_iff_bias {v b s : ℝ} (hv : 0<v) (hb : 0≤b) (hs : 0<s)
    {G : DiagnosticMatrix} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j) :
    testingExponent v G i j b<s ↔ b<budgetBias v G i j s := by
  have hh:=testing_lt_budget (div_pos hv hs) (div_nonneg hb hs.le) hs hG i j hij
  rw [mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ hs.ne'] at hh
  exact hh.trans ((div_lt_iff₀ hs).trans (by rw [mul_comm];rfl))

theorem testing_at_budget {v s : ℝ} (hv : 0<v) (hs : 0<s)
    {G : DiagnosticMatrix} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j) :
    testingExponent v G i j (budgetBias v G i j s)=s := by
  have h:=testing_le_at_contact (div_pos hv hs) hs hG i j hij
  rwa [mul_div_cancel₀ _ hs.ne'] at h

theorem budgetBias_continuous {v s : ℝ} (hv : 0<v) (hs : 0<s)
    {G : DiagnosticMatrix} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j) :
    ContinuousAt (fun x : ℝ×ℝ=>budgetBias x.1 G i j x.2) (v,s) := by
  have h : ContinuousAt (fun x : ℝ×ℝ=>x.1/x.2) (v,s):=continuous_fst.continuousAt.div continuous_snd.continuousAt hs.ne'
  have t := (contact_continuous hG (div_pos hv hs) i j hij).tendsto.comp (f:=fun x : ℝ×ℝ=>x.1/x.2) h.tendsto
  exact (continuous_snd.continuousAt (x:=(v,s))).mul t

theorem bias_at_testing {v b : ℝ} (hv : 0<v) (hb : 0≤b)
    {G : DiagnosticMatrix} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j)
    (hr : 0<testingExponent v G i j b) :
    b=budgetBias v G i j (testingExponent v G i j b) := by
  let r:=testingExponent v G i j b
  let f:=budgetBias v G i j
  have hf : ContinuousAt f r := (budgetBias_continuous hv hr hG i j hij).comp (continuousAt_const.prodMk continuousAt_id)
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds (hf.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi r)))
    filter_upwards [self_mem_nhdsWithin (a:=r) (s:=Ioi r)] with s h
    exact ((testing_iff_bias hv hb (hr.trans h) hG i j hij).mp h).le
  · apply le_of_tendsto_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio r))) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin (a:=r) (s:=Iio r),(lt_mem_nhds hr).filter_mono nhdsWithin_le_nhds] with s h hs
    exact le_of_not_gt (fun h'=> (not_lt_of_ge (le_of_lt h)) ((testing_iff_bias hv hb hs hG i j hij).mpr h'))

theorem testing_tendsto_one {α : Type*} {l : Filter α} {vs bs : α→ℝ} {τ : ℝ}
    (hτ : 0<τ) {G : DiagnosticMatrix} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j)
    (hv : Tendsto vs l (𝓝 τ)) (hb : Tendsto bs l (𝓝 (squaredContact τ G i j)))
    (hn : ∀ᶠ n in l,0≤bs n) :
    Tendsto (fun n=>testingExponent (vs n) G i j (bs n)) l (𝓝 1) := by
  let b:=squaredContact τ G i j
  have hp : 0<b:=(paper_contact_geometry hG hτ i j hij).1
  have he : testingExponent τ G i j b=1:=by simpa [budgetBias,b] using testing_at_budget hτ zero_lt_one hG i j hij
  have cont (s : ℝ) (hs : 0<s) : Tendsto (fun n=>budgetBias (vs n) G i j s) l (𝓝 (budgetBias τ G i j s)) :=
    (budgetBias_continuous hτ hs hG i j hij).tendsto.comp (hv.prodMk_nhds tendsto_const_nhds)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨s,h₁,h₂⟩:=exists_between (max_lt ha zero_lt_one)
    have hs:=(le_max_right ..).trans_lt h₁
    have hh : budgetBias τ G i j s < b := by
      by_contra! h
      rcases h.lt_or_eq with h|h
      · exact (not_lt_of_ge h₂.le) (he ▸ (testing_iff_bias hτ hp.le hs hG i j hij).mpr h)
      · have hh:=testing_at_budget hτ hs hG i j hij
        rw [←h,he] at hh
        exact h₂.ne hh.symm
    filter_upwards [hv.eventually (lt_mem_nhds hτ),hn,(cont s hs).eventually_lt hb hh] with n hvn hbn h
    exact ((le_max_left ..).trans_lt h₁).trans_le (le_of_not_gt (fun h'=>h.not_gt ((testing_iff_bias hvn hbn hs hG i j hij).mp h')))
  · intro a ha
    have ha':=zero_lt_one.trans ha
    have h : b<budgetBias τ G i j a := (testing_iff_bias hτ hp.le ha' hG i j hij).mp (he ▸ ha)
    filter_upwards [hv.eventually (lt_mem_nhds hτ),hn,hb.eventually_lt (cont a ha') h] with n hvn hbn hh
    exact (testing_iff_bias hvn hbn ha' hG i j hij).mpr hh

end
end ConfidenceBalls.Contact
