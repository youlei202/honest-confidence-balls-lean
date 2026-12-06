module

public import ConfidenceBalls.GaussianOrbitInterior
public import ConfidenceBalls.GaussianFaceRadius

/-! The converse at every bounded limiting bias Gram uses the two closed
unit budgets. It holds for arbitrary estimates of the center and radius
under the true Gaussian laws, including randomized estimates. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

def physicalOrbit (ρ : Type*) [Fintype ρ] (L : ℝ) (B : Matrix ι ι ℝ) : Set (Matrix ρ ι ℝ) :=
  {M | scaledGram L M=B}

omit [Fintype ι] [DecidableEq ι] in
theorem orbit_units (d : ℕ) {L : ℝ} (hd : 0<(d:ℝ)) (hL : 0<L) (B : Matrix ι ι ℝ) :
    empiricalOrbit (Fin d) ((L/(d:ℝ))•B)=physicalOrbit (Fin d) L B := by
  ext X
  have he : empirical X=(L/(d:ℝ))•scaledGram L X := by
    unfold empirical scaledGram
    rw [Fintype.card_fin,smul_smul,show L/(d:ℝ)*L⁻¹=(d:ℝ)⁻¹ by field_simp]
  change empirical X=(L/(d:ℝ))•B ↔ scaledGram L X=B
  rw [he]
  exact ⟨fun h=>by
    have hh:=congrArg (fun M : Matrix ι ι ℝ=>(L/(d:ℝ))⁻¹•M) h
    simpa only [smul_smul,inv_mul_cancel₀ (div_pos hL hd).ne',one_smul] using hh,
    fun h=>congrArg _ h⟩

private theorem interpolation_window {τ c z : ℝ} (hτ : 0<τ) (hz : c<z) :
    ∃t a b : ℝ,0<t ∧ t<τ⁻¹ ∧ t<a ∧ a<τ⁻¹ ∧ c*τ⁻¹<b ∧ b<t*z := by
  have hi:=inv_pos.mpr hτ
  have hn : Tendsto (fun t:ℝ=>t*z) (𝓝[<] τ⁻¹) (𝓝 (τ⁻¹*z)) :=
    (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hleft : ∀ᶠ t:ℝ in 𝓝[<] τ⁻¹,t<τ⁻¹:=self_mem_nhdsWithin
  have hpos : ∀ᶠ t:ℝ in 𝓝[<] τ⁻¹,0<t:=(lt_mem_nhds hi).filter_mono nhdsWithin_le_nhds
  have hgap : c*τ⁻¹<τ⁻¹*z:=by simpa only [mul_comm c] using mul_lt_mul_of_pos_left hz hi
  obtain ⟨t,⟨ht2,ht⟩,hg⟩:=(hleft.and hpos |>.and (hn.eventually (lt_mem_nhds hgap))).exists
  obtain ⟨a,hta,ha⟩:=exists_between ht2
  obtain ⟨b,hb,hb'⟩:=exists_between hg
  exact ⟨t,a,b,ht,ht2,hta,ha,hb,hb'⟩

theorem closed_configuration_lower (d : ℕ→ℕ) [∀n,NeZero (d n)] (L : ℕ→ℝ) {τ : ℝ}
    (hτ : 0<τ) (hL0 : ∀n,0<L n) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full ι} (hG : G.PosDef)
    (Bs : ℕ→Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hBs : ∀n,(Bs n).PosSemidef) (hb : Tendsto Bs atTop (𝓝 B))
    (r : ℕ→ℝ) (hr : ∀n,0≤r n)
    (hfeas : ∀n, Experiment.feasible (model (σ := Fin (d n)) G) Prod.fst Set.univ
      (Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) (Bs n)) (ENNReal.ofReal (r n)) (SingleLower.ee (-L n)))
    {S : Full ι} (hj : jointAccept (fun _:Unit=>(none : Option ι)) G τ 1 S)
    {T : Matrix ι ι ℝ} (hT : T.PosDef) (Y M : Matrix η ι ℝ) (hM : Mᵀ*M=B) (he : Yᵀ*Y+T=diag S)
    (hc : wishartCost τ (diag G) T+factorTrace (diag G) (Y-M) 1/2≤1)
    {c : ℝ} (hrc : ∀ᶠ n in atTop,r n^2≤c*L n) : Fiber.value (diag S) (pt S)≤c := by
  by_contra! hz
  obtain ⟨t,a,b,ht,ht',hta,ha,hb0,hb'⟩:=interpolation_window hτ hz
  obtain ⟨V,D,Y',M',hV,hD,hY,hM',hC,hgain⟩:=orbit_interior hG hτ ht ht' hta hj hT Y M he hc
  have hdpos n : 0<(d n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (d n))
  have hinv : Tendsto (fun n=>L n/(d n:ℝ)) atTop (𝓝 τ⁻¹):=by simpa only [inv_div] using hv.inv₀ hτ.ne'
  let grams (n : ℕ):=(L n/(d n:ℝ))•Bs n
  have hg n : (grams n).PosSemidef:=(hBs n).smul (div_nonneg (hL0 n).le (hdpos n).le)
  have heq n : empiricalOrbit (Fin (d n)) (grams n)=physicalOrbit (Fin (d n)) (L n) (Bs n):=
    orbit_units _ (hdpos n) (hL0 n) _
  have hbudget : ∀ᶠ n in atTop,SingleLower.ee (-L n)≤SingleLower.ee (-a*(d n:ℝ)) := by
    filter_upwards [hinv.eventually (lt_mem_nhds ha)] with n hn
    apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    linarith [(lt_div_iff₀ (hdpos n)).mp hn]
  have hrs : ∀ᶠ n in atTop,r n^2≤(d n:ℝ)*b := by
    filter_upwards [((tendsto_const_nhds (x := c)).mul hinv).eventually (ge_mem_nhds hb0),hrc] with n hn hrn
    apply hrn.trans
    have hh : c*L n/(d n:ℝ)≤b:=by simpa only [mul_div_assoc] using hn
    simpa only [mul_comm b] using (div_le_iff₀ (hdpos n)).mp hh
  have hh:=strict_configuration_lower d (SingleLower.dimension_tendsto d L hτ hL hv) hG grams hg (hinv.smul hb)
    r hr (fun n=>SingleLower.ee (-L n)) (fun _=>SingleLower.ee_pos _) a hbudget
    (fun n=>heq n ▸ hfeas n) hV hD Y' M' (hM ▸ hM') hY hC hrs
  exact (not_le_of_gt hb') (hgain.trans hh)

end
end ConfidenceBalls.MultiFace
