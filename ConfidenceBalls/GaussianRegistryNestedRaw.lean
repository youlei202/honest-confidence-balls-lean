module

public import ConfidenceBalls.GaussianRegistryNested

/-! Exact transport of nested Gaussian widths and both kinds of
guarantee to the three raw study means in their physical units. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

def rawPrefix (d : ℕ) (N L : ℝ) (i : Fin 2) (B : ℝ) : Set (State (Fin d) (Fin 2)) :=
  {t | ∃b∈Icc 0 B,t∈rawShell d N L i b}

theorem raw_prefix_eq (d : ℕ) {N : ℝ} (hN : 0<N) (L : ℝ) (i : Fin 2) (B : ℝ) :
    rawPrefix d N L i B=prefixShell d L i (N⁻¹*B) := by
  ext t
  constructor
  · rintro ⟨b,hb,hcov,hw⟩
    refine ⟨N⁻¹*b,⟨mul_nonneg (inv_nonneg.mpr hN.le) hb.1,mul_le_mul_of_nonneg_left hb.2 (inv_nonneg.mpr hN.le)⟩,hcov,?_⟩
    change scaledGram L t.2=N⁻¹•spike b (registry i) at hw
    change scaledGram L t.2=spike (N⁻¹*b) (registry i)
    simpa only [spike,smul_smul] using hw
  · rintro ⟨b,hb,hcov,hw⟩
    refine ⟨N*b,⟨mul_nonneg hN.le hb.1,(mul_le_mul_of_nonneg_left hb.2 hN.le).trans_eq (mul_inv_cancel_left₀ hN.ne' _)⟩,hcov,?_⟩
    change scaledGram L t.2=spike b (registry i) at hw
    change scaledGram L t.2=N⁻¹•spike (N*b) (registry i)
    simpa only [spike,smul_smul,inv_mul_cancel_left₀ hN.ne'] using hw

theorem scale_prefix_valid (d : ℕ) {G : Full (Fin 2)} (hG : G.PosSemidef) {c : ℝ} (hc : 0<c)
    (K : Experiment.Rule (Data (Fin d) (Fin 2)) (E (Fin d))) (i : Fin 2) (L B : ℝ) (r δ : ℝ≥0∞)
    (h : Experiment.valid (model G) Prod.fst K (prefixShell d L i B) r δ) :
    Experiment.valid (model (c^2•G)) Prod.fst (scaledKernel c K) (prefixShell d L i (c^2*B)) (ENNReal.ofReal c*r) δ := by
  intro t ht
  obtain ⟨b,hb,hs⟩:=ht
  let a:=b/c^2
  have hc' : 0<c^2:=sq_pos_of_pos hc
  have hai : a∈Icc 0 B:=⟨div_nonneg hb.1 hc'.le,(div_le_iff₀ hc').mpr (by simpa only [mul_comm B] using hb.2)⟩
  have hn:=Experiment.valid_mono h (fun t (ht : t∈exactShell d L i a)=>⟨a,hai,ht⟩) le_rfl
  have hw:=scale_label_valid hG hc K (freeFace i) L (spike a (registry i)) r δ hn
  apply hw t
  refine ⟨hs.1,?_⟩
  change scaledGram L t.2=c^2•spike a (registry i)
  have he : c^2*a=b:=by dsimp only [a];field_simp
  simpa only [spike,smul_smul,he] using (show scaledGram L t.2=spike b (registry i) from hs.2)

theorem scale_prefix_le (d : ℕ) {G : Full (Fin 2)} (hG : G.PosSemidef) {c : ℝ} (hc : 0<c)
    (L B : ℝ) (i j : Fin 2) : prefixRadius d L (c^2•G) i j (c^2*B)≤ENNReal.ofReal c*prefixRadius d L G i j B := by
  unfold prefixRadius Experiment.radius
  conv_rhs=>rw [sInf_eq_iInf']
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top]
  refine le_iInf ?_
  rintro ⟨r,k,hk,hcov,hw⟩
  let _:=hk
  have hh:=scale_valid hG hc k (coverage (twoFaces i j)) ⊤ _ (by rintro s ⟨J,hJ,hS⟩;exact ⟨J,hJ,scale_nominal _ J s hS⟩) hcov
  rw [ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hc)] at hh
  exact sInf_le ⟨scaledKernel c k,inferInstance,hh,scale_prefix_valid d hG hc k i L B _ _ hw⟩

theorem scale_prefix_radius (d : ℕ) {G : Full (Fin 2)} (hG : G.PosSemidef) {c : ℝ} (hc : 0<c)
    (L B : ℝ) (i j : Fin 2) : prefixRadius d L (c^2•G) i j (c^2*B)=ENNReal.ofReal c*prefixRadius d L G i j B := by
  apply le_antisymm (scale_prefix_le d hG hc L B i j)
  have he:=scale_prefix_le d (hG.smul (sq_nonneg c)) (inv_pos.mpr hc) L (c^2*B) i j
  simp only [smul_smul,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hc.ne'),one_smul,inv_mul_cancel_left₀ (pow_ne_zero _ hc.ne'),ENNReal.ofReal_inv_of_pos hc] at he
  exact (mul_le_mul_right he (ENNReal.ofReal c)).trans_eq
    (ENNReal.mul_inv_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top)

def rawPrefixSquared (d : ℕ) (N L : ℝ) (Γ : Full (Fin 2)) (i j : Fin 2) (B : ℝ) :=
  N*(Experiment.radius (original (N⁻¹•Γ)) Prod.fst (coverage (twoFaces i j)) (rawPrefix d N L i B) (SingleLower.ee (-L))).toReal^2/L

theorem raw_prefix_squared (d : ℕ) {N : ℝ} (hN : 0<N) (L : ℝ) {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (B : ℝ) :
    rawPrefixSquared d N L Γ i j B=prefixSquared d L (diffCov Γ) i j B := by
  have hG : (diffCov Γ).PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  have hh:=scale_prefix_radius d hG.posSemidef (sqrt_pos.mpr (inv_pos.mpr hN)) L B i j
  rw [sq_sqrt (inv_nonneg.mpr hN.le)] at hh
  rw [rawPrefixSquared,raw_prefix_eq _ hN,radius_raw (hΓ.posSemidef.smul (inv_nonneg.mpr hN.le)),diff_precision Γ hN,sq_sqrt (inv_nonneg.mpr hN.le)]
  change N*(prefixRadius d L (N⁻¹•diffCov Γ) i j (N⁻¹*B)).toReal^2/L=_
  rw [hh,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sqrt_nonneg _),mul_pow,sq_sqrt (inv_nonneg.mpr hN.le),mul_inv_cancel_left₀ hN.ne']
  rfl

theorem raw_nested_profile (d : ℕ→ℕ) (N L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀B≥0,|rawPrefixSquared (d n) (N n) (L n) Γ i j B-envelope (diffCov Γ) τ B i j|≤ε := by
  have hG : (diffCov Γ).PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  simpa only [raw_prefix_squared _ (hN _) _ hΓ] using gaussian_nested_profile d L hτ hL hv hG i j hij hε

theorem raw_common_ball_sharp (d : ℕ→ℕ) (N L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j) :
    ∃ K : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (E (Fin (d n))), (∀n,IsMarkovKernel (K n)) ∧
      (∀n,Experiment.valid (original ((N n)⁻¹•Γ)) Prod.fst (K n) (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-L n))) ∧
      ∀u : Bool, let a:=LabelSelection.selected u i j; let f:=LabelSelection.selected (!u) i j
        (∀ (b : ℕ→ℝ), (∀n,0≤b n) → ∀W : ℝ, movingTarget (diffCov Γ) d L b τ a f W →
          ∀ε>0, ∀ᶠ n in atTop, Experiment.valid (original ((N n)⁻¹•Γ)) Prod.fst (K n) (rawShell (d n) (N n) (L n) a (b n))
            (ENNReal.ofReal (√(L n*(W+ε)/N n))) (SingleLower.ee (-L n))) ∧
        ∀ε>0, ∀ᶠ n in atTop, ∀B≥0,Experiment.valid (original ((N n)⁻¹•Γ)) Prod.fst (K n) (rawPrefix (d n) (N n) (L n) a B)
          (ENNReal.ofReal (√(L n*(envelope (diffCov Γ) τ B a f+ε)/N n))) (SingleLower.ee (-L n)) := by
  let G:=diffCov Γ
  have hG : G.PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  obtain ⟨K,hK,hcov,hw⟩:=registry_nested_ball_sharp d L hτ hL hv hG i j hij
  let c n:=√((N n)⁻¹)
  have hc n : 0<c n:=sqrt_pos.mpr (inv_pos.mpr (hN n))
  have hs n : (c n)^2=(N n)⁻¹:=sq_sqrt (inv_nonneg.mpr (hN n).le)
  refine ⟨fun n=>originalRule (scaledKernel (c n) (K n)),fun n=>by let _:=hK n;infer_instance,?_,?_⟩
  · intro n
    apply original_valid (hΓ.posSemidef.smul (inv_nonneg.mpr (hN n).le))
    rw [diff_precision Γ (hN n)]
    have hh:=scale_valid hG.posSemidef (hc n) (K n) (coverage (twoFaces i j)) ⊤ _ (by rintro s ⟨A,hA,hS⟩;exact ⟨A,hA,scale_nominal _ A s hS⟩) (hcov n)
    rwa [ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (hc n))] at hh
  · intro u;dsimp only
    have cap (n : ℕ) (w : ℝ) : ENNReal.ofReal (c n)*ENNReal.ofReal (√(L n*w))=ENNReal.ofReal (√(L n*w/N n)):=by
      rw [← ENNReal.ofReal_mul (hc n).le,div_eq_inv_mul,sqrt_mul (inv_nonneg.mpr (hN n).le)]
    constructor
    · intro b hb W hreg ε hε
      filter_upwards [(hw u).1 b hb W hreg ε hε] with n hn
      apply original_valid (hΓ.posSemidef.smul (inv_nonneg.mpr (hN n).le))
      rw [diff_precision Γ (hN n)]
      let a:=LabelSelection.selected u i j
      have hh:=scale_label_valid hG.posSemidef (hc n) (K n) (freeFace a) (L n) (spike (b n) (registry a)) _ _ hn
      rw [cap] at hh
      change Experiment.valid (model ((c n)^2•G)) Prod.fst _ (nominal (freeFace a)∩Prod.snd ⁻¹' physicalOrbit _ _ ((N n)⁻¹•spike (b n) (registry a))) _ _
      rwa [← hs n]
    · intro ε hε
      filter_upwards [(hw u).2 ε hε] with n hn
      intro B hb
      apply original_valid (hΓ.posSemidef.smul (inv_nonneg.mpr (hN n).le))
      rw [diff_precision Γ (hN n),raw_prefix_eq _ (hN n)]
      have hh:=scale_prefix_valid (d n) hG.posSemidef (hc n) (K n) _ (L n) B _ _ (hn B hb)
      rw [cap] at hh
      change Experiment.valid (model ((c n)^2•G)) Prod.fst _ (prefixShell _ _ _ ((N n)⁻¹*B)) _ _
      rwa [← hs n]

theorem raw_common_ball (d : ℕ→ℕ) (N L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j) :
    ∃ K : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (E (Fin (d n))), (∀n,IsMarkovKernel (K n)) ∧
      (∀n,Experiment.valid (original ((N n)⁻¹•Γ)) Prod.fst (K n) (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-L n))) ∧
      ∀u : Bool, let a:=LabelSelection.selected u i j; let f:=LabelSelection.selected (!u) i j
        (∀ (b : ℕ→ℝ), (∀n,0≤b n) → ∀W : ℝ, sphericalTarget (diffCov Γ) d L b τ a f W →
          ∀ε>0, ∀ᶠ n in atTop, Experiment.valid (original ((N n)⁻¹•Γ)) Prod.fst (K n) (rawShell (d n) (N n) (L n) a (b n))
            (ENNReal.ofReal (√(L n*(W+ε)/N n))) (SingleLower.ee (-L n))) ∧
        ∀ε>0, ∀ᶠ n in atTop, ∀B≥0,Experiment.valid (original ((N n)⁻¹•Γ)) Prod.fst (K n) (rawPrefix (d n) (N n) (L n) a B)
          (ENNReal.ofReal (√(L n*(envelope (diffCov Γ) τ B a f+ε)/N n))) (SingleLower.ee (-L n)) := by
  obtain ⟨K,hK,hcov,hw⟩:=raw_common_ball_sharp d N L hτ hL hv hN hΓ i j hij
  refine ⟨K,hK,hcov,?_⟩
  intro u
  exact ⟨fun b hb W h=>(hw u).1 b hb W (Or.inl h),(hw u).2⟩

end
end ConfidenceBalls.Contact
