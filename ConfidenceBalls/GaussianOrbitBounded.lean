module

public import ConfidenceBalls.GaussianOrbitValueGraph

/-! Continuity and uniform two-sided minimax convergence on every bounded
set of bias Grams. The proof includes all changes of rank at its boundary. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem normalized_configuration_upper (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀B : Matrix ι ι ℝ,(configurationRadius (d n) (L n) G B).toReal^2/L n≤configurationValue G τ B+ε := by
  filter_upwards [hL.eventually_gt_atTop 0,configuration_radius_upper d L hτ hL hv hG hwhite hε] with n hn hh
  intro B
  have hr:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh B)
  rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hr
  have hs:=(sq_le_sq₀ ENNReal.toReal_nonneg (sqrt_nonneg _)).mpr hr
  rw [sq_sqrt (mul_nonneg hn.le (add_nonneg (configuration_nonneg hG hτ B) hε.le))] at hs
  exact (div_le_iff₀ hn).mpr (by simpa only [mul_comm (configurationValue G τ B+ε)] using hs)

theorem converging_configurations (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1)
    (Bs : ℕ→Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hBs : ∀n,(Bs n).PosSemidef) (hb : Tendsto Bs atTop (𝓝 B)) :
    Tendsto (fun n=>(configurationRadius (d n) (L n) G (Bs n)).toReal^2/L n) atTop (𝓝 (configurationValue G τ B)) ∧
    Tendsto (fun n=>configurationValue G τ (Bs n)) atTop (𝓝 (configurationValue G τ B)) := by
  let z:=configurationValue G τ B
  let R (n : ℕ):=configurationRadius (d n) (L n) G (Bs n)
  have hf : ∀ᶠ n in atTop,R n≠⊤:=(configuration_radius_upper d L hτ hL hv hG hwhite zero_lt_one).mono
    fun n h=>ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h (Bs n))
  have hlow (c : ℝ) (hc : c<z) : ∀ᶠ n in atTop,c<(R n).toReal^2/L n := by
    by_cases h0 : c<0
    · filter_upwards [hL.eventually_gt_atTop 0] with n hn
      exact h0.trans_le (div_nonneg (sq_nonneg _) hn.le)
    obtain ⟨b,hb',hz'⟩:=exists_between hc
    have hb0 : 0≤b:=(le_of_not_gt h0).trans hb'.le
    filter_upwards [hL.eventually_gt_atTop 0,hf,configuration_radius_lower d L hτ hL hv hG hwhite Bs hBs hb hb0 hz'] with n hn hfin h
    have hh:=ENNReal.toReal_mono hfin h
    rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hh
    have hsq:=(sq_le_sq₀ (sqrt_nonneg _) ENNReal.toReal_nonneg).mpr hh
    rw [sq_sqrt (mul_nonneg hn.le hb0)] at hsq
    exact hb'.trans_le ((le_div_iff₀ hn).mpr (by simpa only [mul_comm b] using hsq))
  have hvhi (c : ℝ) (hc : z<c) : ∀ᶠ n in atTop,configurationValue G τ (Bs n)<c := by
    let e:=(c-z)/2
    have he : 0<e:=by dsimp only [e];linarith
    filter_upwards [upper_near_configuration hG hτ Bs hb he] with n hn
    exact hn.trans_lt (by change z+e<c;dsimp only [e];linarith)
  refine ⟨tendsto_order.mpr ⟨hlow,?_⟩,tendsto_order.mpr ⟨?_,hvhi⟩⟩
  · intro c hc
    change z<c at hc
    let e:=(c-z)/3
    have he : 0<e:=by dsimp only [e];linarith
    filter_upwards [normalized_configuration_upper d L hτ hL hv hG hwhite he,upper_near_configuration hG hτ Bs hb he] with n hn hB
    exact (hn (Bs n)).trans_lt (by change configurationValue G τ (Bs n)≤z+e at hB;dsimp only [e] at *;linarith)
  · intro c hc
    change c<z at hc
    let e:=(z-c)/3
    have he : 0<e:=by dsimp only [e];linarith
    filter_upwards [normalized_configuration_upper d L hτ hL hv hG hwhite he,
      hlow (c+e) (by dsimp only [e];linarith)] with n hn hr
    have hh:=hn (Bs n)
    change (R n).toReal^2/L n≤configurationValue G τ (Bs n)+e at hh
    linarith

open scoped Matrix.Norms.L2Operator in
theorem bounded_configuration_profile (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1) (b : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀B : Matrix ι ι ℝ,B.PosSemidef→(∀i,B i i≤b)→
      |(configurationRadius (d n) (L n) G B).toReal^2/L n-configurationValue G τ B|≤ε := by
  by_contra! h
  obtain ⟨φ,hφ,hp⟩:=extraction_of_frequently_atTop h
  choose Bs hBs hbound hfail using hp
  have hcube n : Bs n∈cube ι b:=(cube_iff ..).mpr fun i j=>(psd_abs (Bs n) (hBs n) i j).trans (by linarith [hbound n i,hbound n j])
  obtain ⟨B,_,ψ,hψ,hconv⟩:=(compact_cube b).tendsto_subseq hcube
  let ξ:=φ ∘ ψ
  have hξ : Tendsto ξ atTop atTop:=hφ.tendsto_atTop.comp hψ.tendsto_atTop
  obtain ⟨hR,hV⟩:=converging_configurations (d ∘ ξ) (L ∘ ξ) hτ (hL.comp hξ) (hv.comp hξ)
    hG hwhite (Bs ∘ ψ) (fun n=>hBs (ψ n)) hconv
  have hh:=(hR.sub hV).abs
  rw [sub_self,abs_zero] at hh
  obtain ⟨n,hn⟩:=(hh.eventually (gt_mem_nhds hε)).exists
  exact (hfail (ψ n)).not_ge hn.le

end
end ConfidenceBalls.MultiFace
