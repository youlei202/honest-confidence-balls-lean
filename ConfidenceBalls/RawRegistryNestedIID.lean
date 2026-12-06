module

public import ConfidenceBalls.RawRegistryNestedCompact
public import ConfidenceBalls.RawRegistryKnownRates

/-! All nested minimax widths for a compact unknown covariance family
in the actual iid model. Coverage and the radius upper bound hold
uniformly over the covariance family and the row moment class. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

theorem finite_stage (Q : ℕ→ℕ→Prop) (h : ∀j,∀ᶠ n in atTop,Q n j) :
    ∃w : ℕ→ℕ,Tendsto w atTop atTop ∧ ∀ᶠ n in atTop,Q n (w n) := by
  classical
  let S n:=(Finset.range (n+1)).filter (Q n)
  let w n:=if h:(S n).Nonempty then (S n).max' h else 0
  have event (j : ℕ) : ∀ᶠ n in atTop,j∈S n := by
    filter_upwards [eventually_ge_atTop j,h j] with n hn hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq⟩
  refine ⟨w,tendsto_atTop.mpr (fun j=>?_),(event 0).mono (fun n hn=>?_)⟩
  · filter_upwards [event j] with n hn
    dsimp only [w];rw [dite_eq_left ⟨j,hn⟩]
    exact Finset.le_max' _ _ hn
  · dsimp only [w];rw [dite_eq_left ⟨0,hn⟩]
    exact (Finset.mem_filter.mp (Finset.max'_mem (S n) ⟨0,hn⟩)).2

def inverseStage (j : ℕ):=(1:ℝ)/((j:ℝ)+1)

theorem inverseStage_tendsto : Tendsto inverseStage atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

def NestedIidUpper (d n : ℕ→ℕ) (L : ℕ→ℝ) (τ : ℝ) (moment : (t : ℕ)→Measure (V (d t*3))→Prop)
    (family : (t : ℕ)→Set (StudyDesign (d t))) (i j : Fin 2) : Prop :=
  ∃ K : (t : ℕ)→Experiment.Rule (Fin (n t)→V (d t*3)) (V (d t)),(∀t,IsMarkovKernel (K t)) ∧
    (∀t,Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) (K t) {s | s.2.1∈coverage (twoFaces i j)} ⊤ (SingleLower.ee (-L t))) ∧
    ∀u : Bool, ∀ε>0, ∀ᶠ t in atTop, ∀B≥0,∀p : family t,
      Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) (K t)
        {s | s.1=p ∧ s.2.1∈rawPrefix (d t) (n t:ℝ) (L t) (LabelSelection.selected u i j) B}
        (ENNReal.ofReal (√(L t*(envelope (diffCov (block p.val)) τ B (LabelSelection.selected u i j) (LabelSelection.selected (!u) i j)+ε)/(n t:ℝ)))) (SingleLower.ee (-L t))

theorem unknown_nested_upper (d n : ℕ→ℕ) (L l η : ℕ→ℝ) {τ lo top : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hr : Tendsto (fun t=>l t/L t) atTop (𝓝 1)) (hη : Tendsto η atTop (𝓝 0)) (hn : ∀t,0<n t)
    (C : Set (Full (Fin 2))) (hC : IsCompact C) (hPD : ∀G∈C,G.PosDef) (family : (t : ℕ)→Set (StudyDesign (d t)))
    (p₀ : (t : ℕ)→family t) (hfamily : ∀t,∀p : family t,block p.val∈C) (hlo : 0<lo) (hshape : ∀t,∀p : family t,BoundedStudy p.val lo top)
    (i j : Fin 2) (hij : i≠j) (moment : (t : ℕ)→Measure (V (d t*3))→Prop)
    (hcal : ∀ᶠ t in atTop,OriginalBands.{0,0} (d t) (n t) (moment t) lo top (η t) (L t) (l t)) :
    NestedIidUpper d n L τ moment family i j := by
  classical
  let Q t m:=∀q : family t,fittedNested (n:=n t) (family t) q (L t) (l t) τ (η t) (inverseStage m) i j
  obtain ⟨m,hm,hgood⟩:=finite_stage Q (fun m=>compact_fitted_nested d n L l η hτ hL hv hr hη hn C hC hPD family hfamily hlo hshape i j hij
    (show 0 < inverseStage m by unfold inverseStage;positivity))
  let I:=Bool×{b : ℝ // 0≤b}
  let H (t : ℕ) (_ : family t) (g : I):=rawPrefix (d t) (n t:ℝ) (L t) (LabelSelection.selected g.1 i j) g.2
  let r (t : ℕ) (p : family t) (g : I):=ENNReal.ofReal (√(L t*(envelope (diffCov (block p.val)) τ g.2 (LabelSelection.selected g.1 i j)
    (LabelSelection.selected (!g.1) i j)+inverseStage (m t))/(n t:ℝ)))
  let active (t : ℕ):=Q t (m t) ∧ OriginalBands.{0,0} (d t) (n t) (moment t) lo top (η t) (L t) (l t)
  have out (t : ℕ) : ∃K : Experiment.Rule (Fin (n t)→V (d t*3)) (V (d t)),IsMarkovKernel K ∧
      Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) K {s | s.2.1∈coverage (twoFaces i j)} ⊤ (SingleLower.ee (-L t)) ∧
      (active t→∀p : family t,∀g : I,Experiment.valid (Model (family t) (n t) (moment t)) (fun s=>s.2.1.1) K
        {s | s.1=p ∧ s.2.1∈H t p g} (r t p g) (SingleLower.ee (-L t))) := by
    by_cases hs : active t
    · have hgauss : GaussianBands (family t) (n t) meanVector Prod.fst (coverage (twoFaces i j)) (H t) (r t) (η t) (l t):=by
        intro q
        obtain ⟨K,hK,hh,hw⟩:=hs.1 q
        exact ⟨K,hK,hh,fun p hrel g=>hw p hrel g.1 g.2 g.2.2⟩
      obtain ⟨K,hK,hA,hH⟩:=hs.2 (family t) (p₀ t) (hshape t) _ I meanVector Prod.fst (coverage (twoFaces i j)) (H t) (r t) hgauss
      exact ⟨K,hK,hA,fun _=>hH⟩
    · let k : Experiment.Rule (Fin (n t)→V (d t*3)) (V (d t)):=Kernel.deterministic (fun _=>(0,⊤)) measurable_const
      refine ⟨k,inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _)),?_,fun h=>(hs h).elim⟩
      intro s _
      change (Kernel.deterministic _ _ ∘ₘ Model (family t) (n t) (moment t) s) (Experiment.failure s.2.1.1 ⊤)≤_
      rw [Measure.deterministic_comp_eq_map,Measure.map_apply measurable_const (Experiment.measurable_failure _ _)]
      have hem : (fun _ : Fin (n t)→V (d t*3)=>(0,⊤)) ⁻¹' Experiment.failure s.2.1.1 ⊤=∅:=by ext x;simp [Experiment.failure]
      rw [hem,measure_empty];exact bot_le
  choose K hK hA hH using out
  refine ⟨K,hK,hA,?_⟩
  intro u ε hε
  filter_upwards [hcal,hgood,hL.eventually_gt_atTop 0,(inverseStage_tendsto.comp hm).eventually (gt_mem_nhds hε)] with t h₁ h₂ hl h₃
  intro B hB p
  apply Experiment.valid_mono (hH t ⟨h₂,h₁⟩ p (u,⟨B,hB⟩)) subset_rfl
  exact ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₃.le) hl.le) (Nat.cast_nonneg _)))

theorem unknown_nested_profile (d n : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hn : ∀t,0<n t)
    (family : (t : ℕ)→Set (StudyDesign (d t))) (p : (t : ℕ)→family t)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (hp : ∀t,block (p t).val=Γ) (i j : Fin 2) (hij : i≠j)
    (moment : (t : ℕ)→Measure (V (d t*3))→Prop) (hGauss : ∀t,moment t (stdGaussian (V (d t*3))))
    (hu : NestedIidUpper d n L τ moment family i j) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ t in atTop, ∀B≥0, |iidSquared (n:=n t) (family t) (p t) (moment t) (L t) i j (rawPrefix (d t) (n t:ℝ) (L t) i B)-envelope (diffCov Γ) τ B i j|≤ε := by
  have hN t : 0<(n t:ℝ):=by exact_mod_cast hn t
  have hG : (diffCov Γ).PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  obtain ⟨K,hK,hcov,hw⟩:=hu
  filter_upwards [hL.eventually_gt_atTop 0,hw false ε hε,raw_nested_profile d (fun t=>(n t:ℝ)) L hτ hL hv hN hΓ i j hij hε] with t hl hupper hq
  intro B hB
  let H:=rawPrefix (d t) (n t:ℝ) (L t) i B
  let R:=iidRadius (family t) (p t) (n t) (moment t) (coverage (twoFaces i j)) H (SingleLower.ee (-L t))
  let W:=envelope (diffCov Γ) τ B i j
  have hwidth:=hupper B hB (p t)
  rw [hp t] at hwidth
  have upper : R≤ENNReal.ofReal (√(L t*(W+ε)/(n t:ℝ))):=sInf_le ⟨K t,hK t,hcov t,hwidth⟩
  have hhi:=normalized_cap (hN t) hl (add_nonneg (envelope_cap hG hτ hB i j).1 hε.le) upper
  have hlo:=normalized_iid_lower (hn t) (family t) (p t) hΓ.posSemidef (hp t) (moment t) (hGauss t) hl i j H
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top upper)
  have hch:=(abs_le.mp (hq B hB)).1
  change -ε≤rawPrefixSquared (d t) (n t:ℝ) (L t) Γ i j B-W at hch
  change rawPrefixSquared (d t) (n t:ℝ) (L t) Γ i j B≤(n t:ℝ)*R.toReal^2/L t at hlo
  change |(n t:ℝ)*R.toReal^2/L t-W|≤ε
  rw [abs_le]
  constructor <;> linarith

end
end ConfidenceBalls.Raw.Registry
