module

public import ConfidenceBalls.GaussianFaceBlendLoss
public import ConfidenceBalls.MultiGaussianFaceDiscard

/-! No boundary slack remains in the lower bound. Interpolation is
performed simultaneously at the shared diagnostic. A nominal face
allows every diagnostic mean on the exact orbit chosen by the converse. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι Jd : Type*} [Fintype ι] [DecidableEq ι] [Fintype Jd]

theorem closed_faces_lower (d : ℕ→ℕ) [∀n,NeZero (d n)] (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (J : Finset ι) (hJ : ∃A∈F,A⊆J)
    (r : ℕ→ℝ) (hr : ∀n,0≤r n)
    (hfeas : ∀n, Experiment.feasible (model (σ := Fin (d n)) G) Prod.fst (coverage F) (nominal J)
      (ENNReal.ofReal (r n)) (SingleLower.ee (-L n)))
    (H : Matrix ι ι ℝ) (hdiag : jointAccept (Subtype.val : J→ι) (diag G) τ 1 H)
    (Ds : Jd→Full ι) (Fj : Jd→Finset ι) (hfam : ∀j,Fj j∈F)
    (hjoint : ∀ j,jointAccept (incl (Fj j)) G τ 1 (Ds j)) (he : ∀j,diag (Ds j)=H)
    (p : Jd→ℝ) (hp : ∀j,0≤p j) (h1 : ∑j,p j=1) {c : ℝ} (hc : ∀ᶠ n in atTop,r n^2≤c*L n) :
    Fiber.value H (∑j,p j • pt (Ds j))≤c := by
  let z:=Fiber.value H (∑j,p j • pt (Ds j))
  by_contra! hz
  change c<z at hz
  have hi := inv_pos.mpr hτ
  have htend : Tendsto (fun n=>L n/(d n:ℝ)) atTop (𝓝 τ⁻¹) := by
    simpa only [inv_div] using hv.inv₀ hτ.ne'
  have limt : Tendsto (fun t:ℝ=>t*z) (𝓝[<] τ⁻¹) (𝓝 (τ⁻¹*z)) :=
    (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hleft : ∀ᶠ t:ℝ in 𝓝[<] τ⁻¹,t<τ⁻¹ := self_mem_nhdsWithin
  have hpos : ∀ᶠ t:ℝ in 𝓝[<] τ⁻¹,0<t := (lt_mem_nhds hi).filter_mono nhdsWithin_le_nhds
  have hgap : c*τ⁻¹<τ⁻¹*z := by simpa only [mul_comm c] using mul_lt_mul_of_pos_left hz hi
  have hevent : ∀ᶠ t:ℝ in 𝓝[<] τ⁻¹,0<t ∧ t<τ⁻¹ ∧ c*τ⁻¹<t*z := by
    filter_upwards [hleft,hpos,limt.eventually (lt_mem_nhds hgap)] with t h₁ h₂ h₃
    exact ⟨h₂,h₁,h₃⟩
  obtain ⟨t,ht,ht',hg⟩:=hevent.exists
  obtain ⟨a,hta,ha⟩:=exists_between ht'
  obtain ⟨b,hb,hb'⟩:=exists_between hg
  have htτ : t*τ≤1 := ((lt_div_iff₀ hτ).mp (by simpa only [one_div] using ht')).le
  have hdpos n : 0<(d n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (d n))
  have hbgt : ∀ᶠ n in atTop,SingleLower.ee (-L n)≤SingleLower.ee (-a*(d n:ℝ)) := by
    filter_upwards [htend.eventually (lt_mem_nhds ha)] with n hn
    apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    linarith [(lt_div_iff₀ (hdpos n)).mp hn]
  have hc' : ∀ᶠ n in atTop,r n^2≤(d n:ℝ)*b := by
    have hlim:=((tendsto_const_nhds (x := c)).mul htend).eventually (ge_mem_nhds hb)
    filter_upwards [hlim,hc] with n hn hrn
    apply hrn.trans
    have h : c*L n/(d n:ℝ)≤b := by simpa only [mul_div_assoc] using hn
    simpa only [mul_comm b] using (div_le_iff₀ (hdpos n)).mp h
  have hH : H.PosDef := by
    obtain ⟨T,ht0,hst,_⟩:=hdiag
    simpa only [add_sub_cancel] using ht0.add_posSemidef hst
  have hh := strict_faces_lower d (SingleLower.dimension_tendsto d L hτ hL hv) hG F J hJ r hr
    (fun n=>SingleLower.ee (-L n)) (fun _=>SingleLower.ee_pos _) a hbgt hfeas
    (blend (diag G) H τ t) (strict_blend (hG.submatrix (Option.some_injective ι)) _ hτ ht htτ hta hdiag)
    (fun j=>blend G (Ds j) τ t) Fj hfam (fun j=>strict_blend hG _ hτ ht htτ hta (hjoint j))
    (fun j=>by rw [diag_blend,he]) p hp h1 hc'
  exact (not_le_of_gt hb') ((blended_value hG hH Ds p h1 ht htτ).trans hh)

end
end ConfidenceBalls.MultiFace
