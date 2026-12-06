module

public import ConfidenceBalls.GaussianLabelFiber
public import ConfidenceBalls.GaussianOrbitFinite

/-! A single measurable ball covers every label and simultaneously gives
its joint coverage and width on every true configuration. All probability
bounds below concern the original Gaussian row experiment. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι σ η : Type*} [Fintype ι] [Fintype σ] [Fintype η]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq η]

theorem label_orbit_transfer {G H B : Matrix ι ι ℝ} (hG : G.PosDef) {τ v p Q : ℝ} (hv : 0<v) (hτ : 0<τ)
    (hp : 0<p) (hvt : p*v≤τ) (hQ : p*Q≤1) (h : orbitAccept η G v Q H B) :
    orbitAccept η G τ 1 (proxy G τ v p H) (p•B) := by
  obtain ⟨T,Y,M,hT,hY,hM,hc⟩:=h
  have ht : (proxy G τ v p T).PosDef :=
    (hT.smul hp).add_posSemidef (hG.posSemidef.smul (sub_nonneg.mpr hvt))
  refine ⟨proxy G τ v p T,√p•Y,√p•M,ht,?_,?_,?_⟩
  · rw [show (√p•Y)ᵀ*(√p•Y)=p•(Yᵀ*Y) from scaled_factor_gram Y hp.le,← hY]
    simp only [proxy,smul_add];abel
  · exact (scaled_factor_gram M hp.le).trans (congrArg (p • ·) hM)
  · rw [← trace_row_losses,label_factor_scale hp.le,trace_row_losses]
    have hh:=cost_transfer hG hT hv hτ hp hvt
    change wishartCost τ G (proxy G τ v p T)≤p*wishartCost v G T at hh
    linarith only [mul_le_mul_of_nonneg_left hc hp.le,hQ,hh]

omit [DecidableEq η] in
theorem label_at_diagnostic {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (A : Finset ι) {τ : ℝ}
    (hτ : 0<τ) {B H : Matrix ι ι ℝ} (hd : orbitAccept η (diag G) τ 1 H B)
    (hA : (unionFiber G {A} τ H).Nonempty) (hf : (unionFiber G F τ H).Nonempty) :
    max 0 (sSup (Fiber.value H '' convexHull ℝ (unionFiber G F τ H)))≤labelValue η G F A τ B := by
  refine max_le (label_nonneg hG F A hτ B) (csSup_le ((hf.mono (subset_convexHull ℝ _)).image _) ?_)
  intro z hz
  exact le_csSup ⟨_,label_values_bound hG F A hτ B⟩ (mem_insert_of_mem _ ⟨H,hd,hA,hz⟩)

omit [DecidableEq σ] in
theorem label_good_report {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (A : Finset ι) (hA : A∈F)
    {τ v p Q L ε : ℝ} (hτ : 0<τ) (hv : 0<v) (hp : 0<p) (hvt : p*v≤τ) (hQ : p*Q≤1) (hL : 0<L)
    (w : Matrix ι ι ℝ→(ι→ℝ)) (R : Matrix ι ι ℝ→ℝ)
    (hcover : ∀H P,P∈unionFiber G F τ H→Fiber.loss H P (w H)≤R H)
    (hwidth : ∀H,(unionFiber G F τ H).Nonempty→R H≤max 0 (sSup (Fiber.value H '' convexHull ℝ (unionFiber G F τ H)))+ε)
    (θ : E σ) (b : σ→ι→ℝ) (hz : ∀r j,j∈A→b r j=0) (X : Data σ ι)
    (ho : orbitAccept η G v Q (scaledGram L X) (scaledGram L (mean 0 b))) :
    let z:=orbitReport G τ v p L w R (shift θ X)
    edist z.1 θ≤z.2 ∧ z.2≤ENNReal.ofReal (√(L*(labelValue η G F A τ (p•scaledGram L b)+ε)/p)) := by
  let S:=scaledGram L X
  let V:=proxy G τ v p S
  let H:=diag V
  have hS : S.PosSemidef:=by
    unfold S scaledGram;rw [scatter_matrix]
    exact (Studies.diagnostic_gram_psd (Matrix.of X)).smul (inv_nonneg.mpr hL.le)
  have hh : V.IsSymm:=(hS.isHermitian.isSymm.smul p).add (hG.isHermitian.isSymm.smul _)
  have clean (r : σ) (i : Option A) : mean (0:E σ) b r (incl A i)=0 := by
    cases i with
    | none=>rfl
    | some j=>exact hz r j j.2
  have hj : jointAccept (incl A) G τ 1 V := true_project hG (mean 0 b) L hv hτ hp hvt hQ ho id Function.injective_id
    (incl A) (incl_injective A) clean
  have hm : pt V∈unionFiber G F τ H:=⟨A,hA,V,hj,rfl,rfl⟩
  have hm₀ : (unionFiber G {A} τ H).Nonempty:=⟨_,A,Finset.mem_singleton_self _,V,hj,rfl,rfl⟩
  have hd:=orbit_marginal hG some (Option.some_injective ι) hv ho
  change orbitAccept η (diag G) v Q (diag S) (diag (scaledGram L (mean 0 b))) at hd
  rw [diag_mean_gram] at hd
  have hn:=label_orbit_transfer (hG.submatrix (Option.some_injective ι)) hv hτ hp hvt hQ hd
  have he:=hcover H _ hm
  have hw:=(hwidth H ⟨_,hm⟩).trans (add_le_add (label_at_diagnostic hG F A hτ hn hm₀ ⟨_,hm⟩) le_rfl)
  change Fiber.loss (diag V) (pt V) (w H)≤R H at he
  rw [fiber_loss hh] at he
  have hlow:=(loss_proxy G S hG.posSemidef hvt (weights (w H))).trans he
  change p*Gram.loss (scaledGram L X) (weights (w H))≤R H at hlow
  rw [orbit_loss] at hlow
  rw [orbit_shift]
  dsimp only
  constructor
  · rw [edist_dist,dist_eq_norm,add_sub_cancel_left]
    apply ENNReal.ofReal_le_ofReal
    change ‖orbitEstimate X (w H)‖≤√(L*R H/p)
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ hp).mpr
    have hh':=mul_le_mul_of_nonneg_left hlow hL.le
    calc
      _=L*(p*(L⁻¹*‖orbitEstimate X (w H)‖^2)):=by field_simp
      _≤_:=hh'
  · apply ENNReal.ofReal_le_ofReal
    exact sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw hL.le) hp.le)

omit [DecidableEq σ] in
theorem finite_label_rule {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι))
    (h₀ m : ℕ) (hk : Fintype.card (Option ι)≤h₀) (hd : Fintype.card σ=h₀+m)
    {τ L Q ε : ℝ} (hτ : 0<τ) (hL : 0<L) (hv : 0<(m:ℝ)/L) (hQ : 0<Q) (hε : 0<ε) :
    let v:=(m:ℝ)/L
    let p:=shrink τ v Q
    let δ:=(splitLaw (Fin m) (Fin h₀×Option ι) G) (pivotOverflow (Fin m) (Fin h₀×Option ι) G L Q)
    ∃ k : Experiment.Rule (Data σ ι) (E σ), IsMarkovKernel k ∧
      Experiment.valid (model G) Prod.fst k (coverage F) ⊤ δ ∧
      ∀ A∈F, ∀ B : Matrix ι ι ℝ, Experiment.valid (model G) Prod.fst k (nominal A ∩ Prod.snd ⁻¹' physicalOrbit σ L B)
        (ENNReal.ofReal (√(L*(labelValue (Fin h₀) G F A τ (p•B)+ε)/p))) δ := by
  classical
  let v:=(m:ℝ)/L
  let p:=shrink τ v Q
  obtain ⟨hp,hvt,hpQ⟩:=shrink_spec hτ hv hQ
  obtain ⟨w,R,hw,hR,_,hcover,hwidth⟩:=label_selector hG F hτ hε
  let f:=orbitReport (σ:=σ) G τ v p L w R
  have hm : Measurable f:=measurable_orbitReport G τ v p L w R hw hR
  let k:=Kernel.deterministic f hm
  let cap (A : Finset ι) (B : Matrix ι ι ℝ):=ENNReal.ofReal (√(L*(labelValue (Fin h₀) G F A τ (p•B)+ε)/p))
  let δ:=(splitLaw (Fin m) (Fin h₀×Option ι) G) (pivotOverflow (Fin m) (Fin h₀×Option ι) G L Q)
  have valid (A : Finset ι) (hA : A∈F) (B : Matrix ι ι ℝ) :
      Experiment.valid (model G) Prod.fst k (nominal A ∩ Prod.snd ⁻¹' physicalOrbit σ L B) (cap A B) δ := by
    rintro ⟨θ,b⟩ ⟨ha,hb⟩
    change scaledGram L b=B at hb
    have hs:=shifted_model G θ b
    change (Kernel.deterministic f hm ∘ₘ model G (θ,b)) (Experiment.failure θ (cap A B))≤δ
    rw [Measure.deterministic_comp_eq_map,← hs.map_eq,Measure.map_map hm hs.measurable,
      Measure.map_apply (hm.comp hs.measurable) (Experiment.measurable_failure _ _)]
    let P:=observed G (mean 0 b)
    let bad : Set (Data σ ι):={X|¬orbitAccept (Fin h₀) G v Q (scaledGram L X) (scaledGram L (mean 0 b))}
    have hsub : (f ∘ shift θ) ⁻¹' Experiment.failure θ (cap A B) ⊆ bad := by
      intro X hx ho
      have hh:=label_good_report hG F A hA hτ hv hp hvt hpQ hL w R hcover hwidth θ b ha X ho
      rw [hb] at hh
      exact hx.elim (not_lt.mpr hh.1) (not_lt.mpr hh.2)
    apply (measure_mono hsub).trans
    have he:=full_orbit_pivot hG h₀ m hk hd (mean 0 b) hL Q
    exact (ENNReal.toReal_le_toReal (measure_ne_top P bad) (measure_ne_top _ _)).mp he
  refine ⟨k,inferInstance,?_,valid⟩
  intro s hs
  obtain ⟨A,hA,hs⟩:=hs
  exact Experiment.valid_mono (valid A hA (scaledGram L s.2)) (singleton_subset_iff.mpr ⟨hs,rfl⟩) le_top s (mem_singleton _)

end
end ConfidenceBalls.MultiFace
