module

public import ConfidenceBalls.GaussianOrbitPrecision
public import ConfidenceBalls.GaussianOrbitUniform

/-! A single ball attains the entire profile at the original precision.
The formula for unions holds uniformly even when the prescribed family of
Grams changes with dimension. The empty family has value zero. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem physical_configuration_rule (d : ℕ→ℕ) (L N : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1) :
    ∃ k : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) ι) (E (Fin (d n))),
      (∀n,IsMarkovKernel (k n)) ∧ ∀ ε>0, ∀ᶠ n in atTop,
        Experiment.valid (model ((N n)⁻¹•G)) Prod.fst (k n) Set.univ ⊤ (SingleLower.ee (-L n)) ∧
        ∀B : Matrix ι ι ℝ, Experiment.valid (model ((N n)⁻¹•G)) Prod.fst (k n)
          (Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) ((N n)⁻¹•B))
          (ENNReal.ofReal (√((N n)⁻¹)*√(L n*(configurationValue G τ B+ε)))) (SingleLower.ee (-L n)) := by
  obtain ⟨K,hK,hs⟩:=uniform_configuration_upper d L hτ hL hv hG hwhite
  let c (n : ℕ):=√((N n)⁻¹)
  have hc n : 0<c n:=sqrt_pos.mpr (inv_pos.mpr (hN n))
  have he n : (c n)^2=(N n)⁻¹:=sq_sqrt (inv_nonneg.mpr (hN n).le)
  refine ⟨fun n=>scaledKernel (c n) (K n),fun n=>by let _:=hK n;infer_instance,?_⟩
  intro ε hε
  filter_upwards [hs ε hε] with n hn
  have hh:=scale_valid hG.posSemidef (hc n) (K n) Set.univ ⊤ _ (fun _ _=>Set.mem_univ _) hn.1
  rw [he,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (hc n))] at hh
  refine ⟨hh,fun B=>?_⟩
  have hw:=scale_orbit_valid hG.posSemidef (hc n) (K n) (L n) B _ _ (hn.2 B)
  rwa [he,← ENNReal.ofReal_mul (hc n).le] at hw

def unionOrbitRadius (d : ℕ) (L N : ℝ) (G : Full ι) (J : Set (Matrix ι ι ℝ)) :=
  Experiment.radius (model (σ := Fin d) (N⁻¹•G)) Prod.fst Set.univ
    {s | ∃B∈J,s.2∈physicalOrbit (Fin d) L (N⁻¹•B)} (SingleLower.ee (-L))

def unionOrbitValue (G : Full ι) (τ : ℝ) (J : Set (Matrix ι ι ℝ)) :=
  sSup (insert 0 (configurationValue G τ '' J))

theorem uniform_orbit_unions (d : ℕ→ℕ) (L N : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀J : Set (Matrix ι ι ℝ), (∀B∈J,B.PosSemidef) →
      |N n*(unionOrbitRadius (d n) (L n) (N n) G J).toReal^2/L n-unionOrbitValue G τ J|≤ε := by
  obtain ⟨K,hK,hall⟩:=physical_configuration_rule d L N hτ hL hv hN hG hwhite
  filter_upwards [hall ε hε,uniform_configuration_lower d L hτ hL hv hG hwhite hε,hL.eventually_gt_atTop 0] with n hn hlo hl
  intro J hJ
  let q:=unionOrbitValue G τ J
  let R:=unionOrbitRadius (d n) (L n) (N n) G J
  let c:=√((N n)⁻¹)
  have hc : 0<c:=sqrt_pos.mpr (inv_pos.mpr (hN n))
  have hcq : N n*c^2=1:=by rw [show c^2=(N n)⁻¹ from sq_sqrt (inv_nonneg.mpr (hN n).le),mul_inv_cancel₀ (hN n).ne']
  have hb : BddAbove (insert (0:ℝ) (configurationValue G τ '' J)):=by
    refine ⟨max 0 (configurationBound G τ),fun z hz=>?_⟩
    rcases mem_insert_iff.mp hz with rfl|⟨B,_,rfl⟩
    · exact le_max_left ..
    · exact (configuration_le_cap hG hτ B).trans (le_max_right ..)
  have hq : 0≤q:=le_csSup hb (mem_insert ..)
  have hB (B : Matrix ι ι ℝ) (h : B∈J) : configurationValue G τ B≤q:=le_csSup hb (mem_insert_of_mem _ ⟨_,h,rfl⟩)
  have hu : R≤ENNReal.ofReal (c*√(L n*(q+ε))) := by
    refine sInf_le ⟨K n,hK n,hn.1,?_⟩
    rintro s ⟨B,hj,hs⟩
    apply Experiment.valid_mono (hn.2 B) Subset.rfl _ s hs
    apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hc.le)
    exact mul_le_mul_of_nonneg_left (add_le_add (hB _ hj) (le_refl ε)) hl.le
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hreal:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (sqrt_nonneg _))] at hreal
  have hs:=(sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg hc.le (sqrt_nonneg _))).mpr hreal
  rw [mul_pow,sq_sqrt (mul_nonneg hl.le (add_nonneg hq hε.le))] at hs
  have H : N n*R.toReal^2/L n≤q+ε := by
    apply (div_le_iff₀ hl).mpr
    calc
      _≤N n*(c^2*(L n*(q+ε))):=mul_le_mul_of_nonneg_left hs (hN n).le
      _=_:=by rw [← mul_assoc,hcq,one_mul,mul_comm]
  have low : q≤N n*R.toReal^2/L n+ε := by
    apply csSup_le (insert_nonempty _ _)
    intro z hz
    rcases mem_insert_iff.mp hz with rfl|⟨B,hj,rfl⟩
    · exact add_nonneg (div_nonneg (mul_nonneg (hN n).le (sq_nonneg _)) hl.le) hε.le
    have hm : configurationRadius (d n) (L n) ((N n)⁻¹•G) ((N n)⁻¹•B)≤R:=by
      dsimp only [R,unionOrbitRadius,configurationRadius]
      apply Experiment.radius_mono Subset.rfl ?_ _
      intro s hs;exact ⟨B,hj,hs⟩
    have ht:=(sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mpr (ENNReal.toReal_mono hfin hm)
    have hcmp:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (hN n).le) hl.le
    rw [normalized_orbit_precision _ hG.posSemidef (hN n)] at hcmp
    exact (hlo B (hJ B hj)).trans (add_le_add hcmp (le_refl ε))
  exact abs_le.mpr ⟨by linarith only [low],by linarith only [H]⟩

end
end ConfidenceBalls.MultiFace
