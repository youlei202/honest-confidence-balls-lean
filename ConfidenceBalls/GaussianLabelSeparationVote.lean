module

public import ConfidenceBalls.GaussianLabelBudget

/-! A second, coarse vote certifies a label when the competing
closed full-Gram fiber is empty. Its false positives are controlled
by the actual Gaussian pivot, and it identifies diverging biases at
all rates of convergence of the dimension ratio. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

private theorem measurable_empty (G : Full (Fin 2)) {τ : ℝ} (hτ : 0<τ) (A : Finset (Fin 2)) :
    MeasurableSet {H : RegistryGram | unionFiber G {A} τ H=∅} := by
  let k:={z : RegistryGram × Fiber.Point (Fin 2) | z.2∈unionFiber G {A} τ z.1}
  have eq : {H : RegistryGram | unionFiber G {A} τ H=∅}=(Prod.fst '' k)ᶜ := by
    ext H
    constructor
    · rintro h ⟨⟨U,P⟩,hp,rfl⟩
      change P∈unionFiber G {A} τ U at hp
      change unionFiber G {A} τ U=∅ at h
      rw [h] at hp;exact hp.elim
    · intro h
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨P,hP⟩
      exact h ⟨(H,P),hP,rfl⟩
  rw [eq]
  obtain ⟨U,hu,hU⟩:=(union_fiber_graph G {A} hτ).image continuous_fst
  rw [← hU]
  exact (MeasurableSet.iUnion (fun n=>(hu n).isClosed.measurableSet)).compl

private theorem pivot_event {σ : Type*} [Fintype σ] [DecidableEq σ] {G : Full (Fin 2)} (hG : G.PosDef)
    (h₀ m : ℕ) (hk : Fintype.card (Option (Fin 2))≤h₀) (hd : Fintype.card σ=h₀+m)
    {L Q : ℝ} (hL : 0<L) (θ : E σ) (M : σ→Fin 2→ℝ) (Ebad : Set (Data σ (Fin 2))) (he : MeasurableSet Ebad)
    (h : ∀ X, orbitAccept (Fin h₀) G ((m:ℝ)/L) Q (scaledGram L X) (scaledGram L (MultiFace.mean 0 M)) → shift θ X∉Ebad) :
    model G (θ,M) Ebad≤(splitLaw (Fin m) (Fin h₀×Option (Fin 2)) G) (pivotOverflow (Fin m) (Fin h₀×Option (Fin 2)) G L Q) := by
  have hs:=shifted_model G θ M
  rw [← hs.map_eq,Measure.map_apply hs.measurable he]
  let P:=observed G (MultiFace.mean 0 M)
  let bad : Set (Data σ (Fin 2)):={X|¬orbitAccept (Fin h₀) G ((m:ℝ)/L) Q (scaledGram L X) (scaledGram L (MultiFace.mean 0 M))}
  have sub : (shift θ) ⁻¹' Ebad⊆bad:=fun X hx ho=>h X ho hx
  apply (measure_mono sub).trans
  exact (ENNReal.toReal_le_toReal (measure_ne_top P _) (measure_ne_top _ _)).mp (full_orbit_pivot hG h₀ m hk hd (MultiFace.mean 0 M) hL Q)

theorem separation_vote (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j) :
    ∃ (s : ℕ→ℝ) (V : (n : ℕ)→Set (Data (Fin (d n)) (Fin 2))), Tendsto s atTop (𝓝 1) ∧ (∀n,MeasurableSet (V n)) ∧
      (∀n, ∀ θ : E (Fin (d n)), ∀ (M : Fin (d n)→Fin 2→ℝ), (θ,M)∈nominal (freeFace j) →
        model G (θ,M) (V n)≤partBudget (L n)) ∧
      ∀ᶠ n in atTop, ∀ b≥0,squaredContact τ (MultiFace.diag G) i j<s n*b → ∀ t : State (Fin (d n)) (Fin 2),
        t∈Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) (spike b (registry i)) → model G t (V n)ᶜ≤partBudget (L n) := by
  classical
  let J n:=adjusted (L n)
  obtain ⟨hJ,_,hdown⟩:=adjusted_limits L hL
  let h₀:=Fintype.card (Option (Fin 2))
  let m n:=d n-h₀
  let v (n : ℕ):=(m n:ℝ)/J n
  obtain ⟨eq,hv'⟩:=tail_dimension d J hτ hJ (adjusted_dimension d L hL hv) h₀
  obtain ⟨Q,hQ,hQpos,hcal⟩:=pivot_unit (Fin h₀×Option (Fin 2)) hG m J hτ hJ hv'
  let p n:=shrink τ (v n) (Q n)
  have hp : Tendsto p atTop (𝓝 1):=tendsto_shrink hτ hv' hQ
  let s n:=p n*(L n/J n)
  have hscale : Tendsto s atTop (𝓝 1):=by simpa only [one_mul] using hp.mul hdown
  let δ n:=(splitLaw (Fin (m n)) (Fin h₀×Option (Fin 2)) G) (pivotOverflow (Fin (m n)) (Fin h₀×Option (Fin 2)) G (J n) (Q n))
  let active n:=Fintype.card (Fin (d n))=h₀+m n ∧ 0<L n ∧ 0<J n ∧ 0<v n ∧ δ n≤partBudget (L n)
  have good : ∀ᶠ n in atTop,active n := by
    filter_upwards [eq,hL.eventually_gt_atTop 0,hJ.eventually_gt_atTop 0,hv'.eventually (lt_mem_nhds hτ),hcal] with n he hl hj hvn hc
    refine ⟨by rw [Fintype.card_fin];exact he.symm,hl,hj,hvn,?_⟩
    rw [← adjusted_budget (L n)]
    exact (ofReal_measureReal (μ:=splitLaw (Fin (m n)) (Fin h₀×Option (Fin 2)) G)
      (s:=pivotOverflow (Fin (m n)) (Fin h₀×Option (Fin 2)) G (J n) (Q n))).symm.le.trans (ENNReal.ofReal_le_ofReal hc)
  let Z (n : ℕ):=diagnostic (σ:=Fin (d n)) G τ (v n) (p n) (J n)
  let raw n:=(Z n) ⁻¹' {H : RegistryGram | unionFiber G {freeFace j} τ H=∅}
  let V n:=if active n then raw n else ∅
  have hraw n : MeasurableSet (raw n):=(measurable_diagnostic G τ (v n) (p n) (J n)) (measurable_empty G hτ _)
  have hm n : MeasurableSet (V n):=by dsimp only [V];split_ifs;exact hraw n;exact MeasurableSet.empty
  refine ⟨s,V,hscale,hm,?_,?_⟩
  · intro n θ M hM
    by_cases ha : active n
    · rw [show V n=raw n from ite_eq_left ha]
      obtain ⟨hpos,hvt,hpQ⟩:=shrink_spec hτ ha.2.2.2.1 (zero_lt_one.trans (hQpos n))
      apply le_trans (b:=δ n) _ ha.2.2.2.2
      apply pivot_event hG h₀ (m n) le_rfl ha.1 ha.2.2.1 θ M _ (hraw n)
      intro X ho hem
      change unionFiber G {freeFace j} τ (diagnostic G τ (v n) (p n) (J n) (shift θ X))=∅ at hem
      rw [diagnostic_shift] at hem
      have clean (r : Fin (d n)) (k : Option (freeFace j)) : MultiFace.mean (0:E (Fin (d n))) M r (incl (freeFace j) k)=0 := by
        cases k with
        | none=>rfl
        | some k=>exact hM r k k.2
      have hj:=true_project hG (MultiFace.mean 0 M) (J n) ha.2.2.2.1 hτ hpos hvt hpQ ho id Function.injective_id
        (incl (freeFace j)) (incl_injective _) clean
      have hh : (unionFiber G {freeFace j} τ (Z n X)).Nonempty:=⟨_,freeFace j,Finset.mem_singleton_self _,_,hj,rfl,rfl⟩
      exact hh.ne_empty hem
    · rw [show V n=∅ from ite_eq_right ha,measure_empty];exact bot_le
  · filter_upwards [good] with n ha
    intro b hb hbig t ht
    obtain ⟨θ,M⟩:=t
    change scaledGram (L n) M=spike b (registry i) at ht
    obtain ⟨hpos,hvt,hpQ⟩:=shrink_spec hτ ha.2.2.2.1 (zero_lt_one.trans (hQpos n))
    rw [show V n=raw n from ite_eq_left ha]
    apply le_trans (b:=δ n) _ ha.2.2.2.2
    apply pivot_event hG h₀ (m n) le_rfl ha.1 ha.2.2.1 θ M _ (hraw n).compl
    intro X ho hem
    change ¬unionFiber G {freeFace j} τ (diagnostic G τ (v n) (p n) (J n) (shift θ X))=∅ at hem
    rw [diagnostic_shift] at hem
    have hD:=orbit_marginal hG some (Option.some_injective (Fin 2)) ha.2.2.2.1 ho
    change orbitAccept FactorIndex (MultiFace.diag G) (v n) (Q n) (MultiFace.diag (scaledGram (J n) X))
      (MultiFace.diag (scaledGram (J n) (MultiFace.mean 0 M))) at hD
    have hu : scaledGram (J n) M=(L n/J n)•spike b (registry i):=(gram_units ha.2.1 ha.2.2.1 M).trans (congrArg ((L n/J n)•·) ht)
    rw [diag_mean_gram,hu] at hD
    have hN:=label_orbit_transfer (hG.submatrix (Option.some_injective (Fin 2))) ha.2.2.2.1 hτ hpos hvt hpQ hD
    have he : p n•((L n/J n)•spike b (registry i))=spike (s n*b) (registry i):=by simp only [s,spike,smul_smul,mul_assoc]
    rw [he] at hN
    exact hem (no_competitor (0:FactorIndex) hG hτ (mul_nonneg (mul_nonneg hpos.le (div_nonneg ha.2.1.le ha.2.2.1.le)) hb) i j hij hbig hN)

end
end ConfidenceBalls.Contact
