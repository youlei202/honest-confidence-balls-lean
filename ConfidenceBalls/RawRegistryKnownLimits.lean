module

public import ConfidenceBalls.RawRegistryKnownRule

/-! Matching lower and upper iid minimax limits. At a fixed covariance
the width takes a supremum over all standardized row laws in the class,
while the Gaussian submodel supplies the exact-sphere and nested lower bounds. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def iidSquared {d n : ℕ} (family : Set (StudyDesign d)) (p : family) (moment : Measure (V (d*3))→Prop)
    (L : ℝ) (i j : Fin 2) (H : Set (State (Fin d) (Fin 2))) :=
  (n:ℝ)*(iidRadius family p n moment (coverage (twoFaces i j)) H (SingleLower.ee (-L))).toReal^2/L

theorem normalized_cap {N L W : ℝ} (hN : 0<N) (hL : 0<L) (hW : 0≤W) {r : ℝ≥0∞}
    (h : r≤ENNReal.ofReal (√(L*W/N))) : N*r.toReal^2/L≤W := by
  have he:=ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at he
  have hs:=(sq_le_sq₀ ENNReal.toReal_nonneg (sqrt_nonneg _)).mpr he
  rw [sq_sqrt (div_nonneg (mul_nonneg hL.le hW) hN.le)] at hs
  apply (div_le_iff₀ hL).mpr
  linarith only [(le_div_iff₀ hN).mp hs]

theorem normalized_iid_lower {d n : ℕ} (hn : 0<n) (family : Set (StudyDesign d)) (p : family)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosSemidef) (he : block p.val=Γ) (moment : Measure (V (d*3))→Prop) (hG : moment (stdGaussian (V (d*3))))
    {L : ℝ} (hL : 0<L) (i j : Fin 2) (H : Set (State (Fin d) (Fin 2)))
    (hf : iidRadius family p n moment (coverage (twoFaces i j)) H (SingleLower.ee (-L))≠⊤) :
    (n:ℝ)*(Experiment.radius (original ((n:ℝ)⁻¹•Γ)) Prod.fst (coverage (twoFaces i j)) H (SingleLower.ee (-L))).toReal^2/L ≤
      iidSquared (n:=n) family p moment L i j H := by
  have hp : (block p.val).PosSemidef:=he ▸ hΓ
  have hh:=iid_lower hn family p hp moment hG (coverage (twoFaces i j)) H (SingleLower.ee (-L))
  rw [he] at hh
  have hs:=(sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mpr (ENNReal.toReal_mono hf hh)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)) hL.le

def IidProfile (contact : Prop) (d n : ℕ→ℕ) (L : ℕ→ℝ) (τ : ℝ) (Γ : Full (Fin 2))
    (moment : (t : ℕ)→Measure (V (d t*3))→Prop) (family : (t : ℕ)→Set (StudyDesign (d t))) (i j : Fin 2) : Prop :=
  (∀ (b : ℕ→ℝ), (∀t,0≤b t) → ∀W : ℝ,iidTarget contact Γ d L b τ i j W → ∀p : (t : ℕ)→family t,
    Tendsto (fun t=>iidSquared (n:=n t) (family t) (p t) (moment t) (L t) i j (rawShell (d t) (n t:ℝ) (L t) i (b t))) atTop (𝓝 W)) ∧
  ∀ε>0, ∀ᶠ t in atTop, ∀B≥0,∀p : family t,
    |iidSquared (n:=n t) (family t) p (moment t) (L t) i j (rawPrefix (d t) (n t:ℝ) (L t) i B)-envelope (diffCov Γ) τ B i j|≤ε

theorem profile_of_known_upper (contact : Prop) (d n : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hn : ∀t,0<n t)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j)
    (moment : (t : ℕ)→Measure (V (d t*3))→Prop) (family : (t : ℕ)→Set (StudyDesign (d t)))
    (hsame : ∀t,∀p : family t,block p.val=Γ) (hGaussian : ∀t,moment t (stdGaussian (V (d t*3))))
    (hu : IidUpper contact d n L τ Γ moment family i j) : IidProfile contact d n L τ Γ moment family i j := by
  have hN t : 0<(n t:ℝ):=by exact_mod_cast hn t
  let G:=diffCov Γ
  have hG : G.PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  obtain ⟨K,hK,hcov,hw⟩:=hu
  constructor
  · intro b hb W ht p
    have hg:=registry_squared_limit d (fun t=>(n t:ℝ)) L b hτ hL hv hN hΓ i j hij hb (iid_target_regime ht)
    have hW : 0≤W:=le_of_tendsto_of_tendsto tendsto_const_nhds hg ((hL.eventually_gt_atTop 0).mono (fun t hl=>div_nonneg (mul_nonneg (hN t).le (sq_nonneg _)) hl.le))
    let S t:=rawShell (d t) (n t:ℝ) (L t) i (b t)
    let R t:=iidRadius (family t) (p t) (n t) (moment t) (coverage (twoFaces i j)) (S t) (SingleLower.ee (-L t))
    have cap (e : ℝ) (he : 0<e) : ∀ᶠ t in atTop,R t≤ENNReal.ofReal (√(L t*(W+e)/(n t:ℝ))) :=
      ((hw false).1 b hb W ht e he).mono fun t hv'=>sInf_le ⟨K t,hK t,hcov t,hv' (p t)⟩
    apply tendsto_order.mpr
    constructor
    · intro c hc
      filter_upwards [hL.eventually_gt_atTop 0,cap 1 zero_lt_one,hg.eventually (lt_mem_nhds hc)] with t hl hf hq
      exact hq.trans_le (normalized_iid_lower (hn t) (family t) (p t) hΓ.posSemidef (hsame t _) (moment t) (hGaussian t) hl i j (S t)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf))
    · intro c hc
      let e:=(c-W)/2
      have he : 0<e:=by dsimp only [e];linarith
      filter_upwards [hL.eventually_gt_atTop 0,cap e he] with t hl hcap
      exact (normalized_cap (hN t) hl (add_nonneg hW he.le) hcap).trans_lt (by dsimp only [e];linarith)
  · intro ε hε
    filter_upwards [hL.eventually_gt_atTop 0,(hw false).2 ε hε,raw_nested_profile d (fun t=>(n t:ℝ)) L hτ hL hv hN hΓ i j hij hε] with t hl hu hq
    intro B hB p
    let H:=rawPrefix (d t) (n t:ℝ) (L t) i B
    let R:=iidRadius (family t) p (n t) (moment t) (coverage (twoFaces i j)) H (SingleLower.ee (-L t))
    let W:=envelope G τ B i j
    have upper : R≤ENNReal.ofReal (√(L t*(W+ε)/(n t:ℝ))):=sInf_le ⟨K t,hK t,hcov t,hu B hB p⟩
    have hhi:=normalized_cap (hN t) hl (add_nonneg (envelope_cap hG hτ hB i j).1 hε.le) upper
    have hlo:=normalized_iid_lower (hn t) (family t) p hΓ.posSemidef (hsame t _) (moment t) (hGaussian t) hl i j H
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top upper)
    have hch:=(abs_le.mp (hq B hB)).1
    change -ε≤rawPrefixSquared (d t) (n t:ℝ) (L t) Γ i j B-W at hch
    change rawPrefixSquared (d t) (n t:ℝ) (L t) Γ i j B≤(n t:ℝ)*R.toReal^2/L t at hlo
    change |(n t:ℝ)*R.toReal^2/L t-W|≤ε
    rw [abs_le]
    constructor <;> linarith

end
end ConfidenceBalls.Raw.Registry
