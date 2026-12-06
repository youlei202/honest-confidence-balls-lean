module

public import ConfidenceBalls.GaussianLabelInterpolation

/-! The closed unit-budget Gaussian label game is a statistical lower
bound whenever its competing faces admit a single strict reference at
the true nominal configuration. The strict reference may have different
mean orientations in each alternative face. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι η γ Jd : Type*} [Fintype ι] [Fintype η] [Fintype γ] [Fintype Jd]
  [DecidableEq ι] [DecidableEq η] [DecidableEq γ]

omit [DecidableEq η] in
theorem nominal_posdef {G H B : Matrix ι ι ℝ} {τ z : ℝ} (h : orbitAccept η G τ z H B) : H.PosDef := by
  obtain ⟨T,Y,_,ht,hy,_,_⟩:=h
  rw [← hy,add_comm]
  exact ht.add_posSemidef (by simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Y)

theorem label_closed_lower (d : ℕ→ℕ) [∀n,NeZero (d n)] (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL0 : ∀n,0<L n) (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (hF : F.Nonempty)
    (Bs : ℕ→Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hBs : ∀n,(Bs n).PosSemidef) (hb : Tendsto Bs atTop (𝓝 B))
    (hclean : ∀n,physicalOrbit (Fin (d n)) (L n) (Bs n) ⊆ unionClean (Fin (d n)) F)
    (r : ℕ→ℝ) (hr : ∀n,0≤r n)
    (hfeas : ∀n,Experiment.feasible (model (σ:=Fin (d n)) G) Prod.fst (coverage F)
      (Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) (Bs n)) (ENNReal.ofReal (r n)) (SingleLower.ee (-L n)))
    (H K : Matrix ι ι ℝ) {z : ℝ} (hz : z<1) (hn : orbitAccept η (diag G) τ 1 H B)
    (hn₀ : orbitAccept γ (diag G) τ z K B) (Ds Us : Jd→Full ι) (Fj : Jd→Finset ι) (hfam : ∀j,Fj j∈F)
    (hj : ∀j,jointAccept (incl (Fj j)) G τ 1 (Ds j)) (he : ∀j,diag (Ds j)=H)
    (hj₀ : ∀j,jointAccept (incl (Fj j)) G τ z (Us j)) (he₀ : ∀j,diag (Us j)=K)
    (p : Jd→ℝ) (hp : ∀j,0≤p j) (h1 : ∑j,p j=1) {c : ℝ} (hc : ∀ᶠ n in atTop,r n^2≤c*L n) :
    Fiber.value H (∑j,p j • pt (Ds j))≤c := by
  let w:=Fiber.value H (∑j,p j•pt (Ds j))
  by_contra! hgap
  change c<w at hgap
  have hh : Tendsto (fun t:ℝ=>t*w) (𝓝[<] 1) (𝓝 w) := by
    have ht : Tendsto (fun t:ℝ=>t*w) (𝓝[<] 1) (𝓝 (1*w)):=
      (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [one_mul] using ht
  have pos : ∀ᶠ t:ℝ in 𝓝[<] 1,0<t:=(lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hleft : ∀ᶠ t:ℝ in 𝓝[<] 1,t<1:=self_mem_nhdsWithin
  obtain ⟨a,⟨ha,ha'⟩,hwin⟩:=(pos.and hleft |>.and (hh.eventually (lt_mem_nhds hgap))).exists
  let b:=1-a
  have hb' : 0<b:=sub_pos.mpr ha'
  have hab : a+b=1:=by dsimp only [b];ring
  have hbudget : a*1+b*z<1:=by linarith only [mul_lt_mul_of_pos_left hz hb',hab]
  have hden:=label_units_lower d L hτ hL0 hL hv hG F hF Bs hBs hb hclean r hr hfeas (a•H+b•K) hbudget
    (orbit_mix_cost (diag G) hτ hn hn₀ ha.le hb'.le hab) (fun j=>a•Ds j+b•Us j) Fj hfam
    (fun j=>joint_mix_cost _ G hτ (hj j) (hj₀ j) ha.le hb'.le hab)
    (fun j=>congrArg₂ (·+·) (congrArg (a • ·) (he j)) (congrArg (b • ·) (he₀ j))) p hp h1 hc
  have hpsd j : (Us j).PosSemidef := by
    obtain ⟨T,ht,hs,_⟩:=hj₀ j
    simpa only [add_sub_cancel] using (ht.add_posSemidef hs).posSemidef
  exact hwin.not_ge ((mixture_value_lower (nominal_posdef hn) (nominal_posdef hn₀) Ds Us hpsd he₀ p hp h1 ha hb'.le).trans hden)

end
end ConfidenceBalls.MultiFace
