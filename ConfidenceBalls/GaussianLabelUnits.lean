module

public import ConfidenceBalls.GaussianLabelStrict
public import ConfidenceBalls.GaussianOrbitShrink

/-! Conversion of the moving-shell, multiple-face lower bound to the
confidence units of the optimization problem. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι η κ Jd : Type*} [Fintype ι] [Fintype η] [Fintype κ] [Fintype Jd]
  [DecidableEq ι] [DecidableEq η] [DecidableEq κ]

theorem trace_row_losses (G : Matrix ι ι ℝ) (Z : Matrix η ι ℝ) :
    factorTrace G Z 1=∑r,Gram.loss G⁻¹ (Z r) := by
  rw [factorTrace,Matrix.mul_one,Matrix.trace_mul_comm (Z*G⁻¹),← Matrix.mul_assoc,
    Matrix.trace_mul_comm (Zᵀ*Z) G⁻¹]
  exact (scatter_matrix Z ▸ trace_scatter G⁻¹ Z)

theorem divergence_units {G T : Matrix ι ι ℝ} (hT : T.PosDef) {τ : ℝ} (hτ : 0<τ) :
    divergence G (τ⁻¹•T)=τ⁻¹*wishartCost τ G T := by
  have hh:=cost_scale (G := G) (hT.smul (inv_pos.mpr hτ)) hτ
  rw [smul_smul,mul_inv_cancel₀ hτ.ne',one_smul] at hh
  rw [hh,← mul_assoc,inv_mul_cancel₀ hτ.ne',one_mul]

theorem joint_units (f : κ→ι) {G S : Matrix ι ι ℝ} {τ z a : ℝ} (hτ : 0<τ)
    (hz : τ⁻¹*z<a) (hh : jointAccept f G τ z S) :
    strictFace f G a (τ⁻¹•S) := by
  obtain ⟨T,ht,hs,hc⟩:=hh
  have tt:=inv_pos.mpr hτ
  refine ⟨_,ht.smul tt,show (τ⁻¹•S-τ⁻¹•T).PosSemidef by rw [← smul_sub];exact hs.smul tt.le,?_⟩
  rw [← smul_sub,show (τ⁻¹•(S-T)).submatrix f f=τ⁻¹•(S-T).submatrix f f from rfl,
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,divergence_units ht hτ]
  linarith only [mul_le_mul_of_nonneg_left hc tt.le,hz]

theorem label_factor_scale {p : ℝ} (hp : 0≤p) (Y M : Matrix η ι ℝ) (G : Matrix ι ι ℝ) :
    factorTrace G (√p•Y-√p•M) 1=p*factorTrace G (Y-M) 1 := by
  rw [← smul_sub]
  simp only [factorTrace,Matrix.mul_one,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← sq,sq_sqrt hp,trace_smul,smul_eq_mul]

set_option maxHeartbeats 550000 in
theorem label_units_lower (d : ℕ→ℕ) [∀n,NeZero (d n)] (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL0 : ∀n,0<L n) (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (hF : F.Nonempty)
    (Bs : ℕ→Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hBs : ∀n,(Bs n).PosSemidef) (hb : Tendsto Bs atTop (𝓝 B))
    (hclean : ∀n,physicalOrbit (Fin (d n)) (L n) (Bs n) ⊆ unionClean (Fin (d n)) F)
    (r : ℕ→ℝ) (hr : ∀n,0≤r n)
    (hfeas : ∀n,Experiment.feasible (model (σ:=Fin (d n)) G) Prod.fst (coverage F)
      (Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) (Bs n)) (ENNReal.ofReal (r n)) (SingleLower.ee (-L n)))
    (H : Matrix ι ι ℝ) {z : ℝ} (hz : z<1) (hn : orbitAccept η (diag G) τ z H B)
    (Ds : Jd→Full ι) (Fj : Jd→Finset ι) (hfam : ∀j,Fj j∈F)
    (hj : ∀j,jointAccept (incl (Fj j)) G τ z (Ds j)) (he : ∀j,diag (Ds j)=H)
    (p : Jd→ℝ) (hp : ∀j,0≤p j) (h1 : ∑j,p j=1) {c : ℝ} (hc : ∀ᶠ n in atTop,r n^2≤c*L n) :
    Fiber.value H (∑j,p j • pt (Ds j))≤c := by
  let z' := Fiber.value H (∑j,p j • pt (Ds j))
  by_contra! hgap
  change c<z' at hgap
  have tt:=inv_pos.mpr hτ
  obtain ⟨a,ha,ha'⟩:=exists_between (show τ⁻¹*z<τ⁻¹ by simpa using mul_lt_mul_of_pos_left hz tt)
  obtain ⟨b,hb₀,hb₁⟩:=exists_between (mul_lt_mul_of_pos_left hgap tt)
  have hdpos n : 0<(d n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (d n))
  have hinv : Tendsto (fun n=>L n/(d n:ℝ)) atTop (𝓝 τ⁻¹):=by simpa only [inv_div] using hv.inv₀ hτ.ne'
  let grams (n : ℕ):=(L n/(d n:ℝ))•Bs n
  have hg n : (grams n).PosSemidef:=(hBs n).smul (div_nonneg (hL0 n).le (hdpos n).le)
  have heq n : empiricalOrbit (Fin (d n)) (grams n)=physicalOrbit (Fin (d n)) (L n) (Bs n):=
    orbit_units _ (hdpos n) (hL0 n) _
  have hbudget : ∀ᶠ n in atTop,SingleLower.ee (-L n)≤SingleLower.ee (-a*(d n:ℝ)) := by
    filter_upwards [hinv.eventually (lt_mem_nhds ha')] with n hh
    apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    linarith [(lt_div_iff₀ (hdpos n)).mp hh]
  have hrs : ∀ᶠ n in atTop,r n^2≤(d n:ℝ)*b := by
    filter_upwards [(hinv.mul (tendsto_const_nhds (x := c))).eventually (ge_mem_nhds hb₀),hc] with n hn hrn
    apply hrn.trans
    have hh : c*L n/(d n:ℝ)≤b:=by simpa only [div_mul_eq_mul_div,mul_comm (L n) c] using hn
    simpa only [mul_comm b] using (div_le_iff₀ (hdpos n)).mp hh
  obtain ⟨T,Y,M,hT,hY,hM,hcost⟩:=hn
  have hH : H.PosDef := by rw [← hY,add_comm]; exact hT.add_posSemidef (by simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Y)
  let Y':=√(τ⁻¹)•Y
  let M':=√(τ⁻¹)•M
  have hM' : (M')ᵀ*M'=τ⁻¹•B := by
    exact (scaled_factor_gram M tt.le).trans (congrArg (τ⁻¹ • ·) hM)
  have hY' : (Y')ᵀ*Y'+τ⁻¹•T=τ⁻¹•H := by
    rw [← hY,smul_add]; exact congrArg (·+τ⁻¹•T) (scaled_factor_gram Y tt.le)
  have hcost' : divergence (diag G) (τ⁻¹•T)+factorTrace (diag G) (Y'-M') 1/2<a := by
    rw [divergence_units hT hτ,label_factor_scale tt.le Y M,trace_row_losses]
    linarith only [mul_le_mul_of_nonneg_left hcost tt.le,ha]
  have hden:=strict_label_orbit_lower d (SingleLower.dimension_tendsto d L hτ hL hv) hG F hF grams hg (hinv.smul hb)
    (fun n=>heq n ▸ hclean n) r hr (fun n=>SingleLower.ee (-L n)) (fun _=>SingleLower.ee_pos _) a hbudget
    (fun n=>heq n ▸ hfeas n) (hT.smul tt) Y' M' hM' hY' hcost' (fun j=>τ⁻¹•Ds j) Fj hfam
    (fun j=>joint_units _ hτ ha (hj j)) (fun j=>congrArg (τ⁻¹ • ·) (he j)) p hp h1 hrs
  have hscale : τ⁻¹*τ=1:=inv_mul_cancel₀ hτ.ne'
  have hgain:=blended_value hG hH Ds p h1 tt hscale.le
  simp only [blend,hscale,sub_self,zero_smul,add_zero] at hgain
  exact hb₁.not_ge (hgain.trans hden)

end
end ConfidenceBalls.MultiFace
