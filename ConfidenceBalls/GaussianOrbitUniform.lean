module

public import ConfidenceBalls.GaussianOrbitSpectral
public import ConfidenceBalls.GaussianOrbitPaddingLimit

/-! The converse holds uniformly over the entire cone of nominal bias
Grams. Compact spectral approximation plus the finite statistical padding
comparison handles every pattern of diverging eigenvalues. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem uniform_configuration_lower (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀B : Matrix ι ι ℝ,B.PosSemidef→
      configurationValue G τ B≤(configurationRadius (d n) (L n) G B).toReal^2/L n+ε := by
  by_contra! h
  obtain ⟨φ,hφ,hp⟩:=extraction_of_frequently_atTop h
  choose B hB hfail using hp
  let e:=ε/3
  have he : 0<e:=div_pos hε (by norm_num)
  obtain ⟨ψ,hψ,C,C₀,hC,hlim,happrox⟩:=compact_approximation hG hwhite hτ he B hB
  let ξ:=φ ∘ ψ
  have hξ : Tendsto ξ atTop atTop:=hφ.tendsto_atTop.comp hψ.tendsto_atTop
  let k:=Fintype.card ι
  let m (n : ℕ):=d (ξ n)-k
  obtain ⟨hcard,hv'⟩:=tail_dimension (d ∘ ξ) (L ∘ ξ) hτ (hL.comp hξ) (hv.comp hξ) k
  have hlow:=(converging_configurations m (L ∘ ξ) hτ (hL.comp hξ) hv' hG hwhite C (fun n=>(hC n).1) hlim).1
  let z:=configurationValue G τ C₀
  have hh : z-e<z:=by linarith
  have hfinite:=configuration_radius_upper (d ∘ ξ) (L ∘ ξ) hτ (hL.comp hξ) (hv.comp hξ) hG hwhite zero_lt_one
  obtain ⟨n,hl,hcard',hlo,hfin,ha⟩:=((hL.comp hξ).eventually_gt_atTop 0 |>.and (hcard.and
    ((hlow.eventually (lt_mem_nhds hh)).and (hfinite.and happrox)))).exists
  have hkn : k≤d (ξ n):=by change k+(d (ξ n)-k)=d (ξ n) at hcard';omega
  have hpadded:=actual_padding (d (ξ n)) hl G (hC n).2 hkn
  have htop:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfin (B (ψ n)))
  have hs:=(sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mpr (ENNReal.toReal_mono htop hpadded)
  have hr:=div_le_div_of_nonneg_right hs hl.le
  change (configurationRadius (m n) (L (ξ n)) G (C n)).toReal^2/L (ξ n)≤_ at hr
  change z-e<(configurationRadius (m n) (L (ξ n)) G (C n)).toReal^2/L (ξ n) at hlo
  change configurationValue G τ (B (ψ n))≤z+e at ha
  have hf:=hfail (ψ n)
  change (configurationRadius (d (ξ n)) (L (ξ n)) G (B (ψ n))).toReal^2/L (ξ n)+ε<configurationValue G τ (B (ψ n)) at hf
  have hbad : z-e+ε<z+e:=(add_lt_add_of_lt_of_le (hlo.trans_le hr) (le_refl ε)).trans (hf.trans_le ha)
  dsimp only [e] at hbad;linarith only [hbad,hε]

theorem uniform_configuration_profile (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀B : Matrix ι ι ℝ,B.PosSemidef→
      |(configurationRadius (d n) (L n) G B).toReal^2/L n-configurationValue G τ B|≤ε := by
  filter_upwards [uniform_configuration_lower d L hτ hL hv hG hwhite hε,
    normalized_configuration_upper d L hτ hL hv hG hwhite hε] with n hl hu
  intro B hB
  exact abs_le.mpr ⟨by linarith [hl B hB],by linarith [hu B]⟩

end
end ConfidenceBalls.MultiFace
