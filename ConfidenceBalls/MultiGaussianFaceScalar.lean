module

public import ConfidenceBalls.MultiGaussianFaceCompact

/-! Scalar certificates for retaining reliable contrasts and bounding
the trusted Gram. Classical chi-square upper-root cutoffs satisfy this
certificate. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Topology

noncomputable section

def scalar (g : ℝ) : Matrix Unit Unit ℝ := fun _ _=>g

theorem scalar_pd {g : ℝ} (hg : 0<g) : (scalar g).PosDef := by
  have he : scalar g=g • (1 : Matrix Unit Unit ℝ) := by ext i j;cases i;cases j;simp [scalar]
  rw [he];exact PosDef.one.smul hg

def safeCut (τ g b : ℝ) : Prop :=
  ∃ u>g, 2≤τ*(log g-log u)+(g⁻¹-u⁻¹)*b

theorem safe_of_chi_cost {τ g b : ℝ} (hτ : 0<τ) (hg : 0<g) (hb : τ*g<b)
    (hcost : 1≤(b/g-τ-τ*log (b/(τ*g)))/2) : safeCut τ g b := by
  have hb' : 0<b := (mul_pos hτ hg).trans hb
  refine ⟨b/τ,(lt_div_iff₀ hτ).mpr (by linarith),?_⟩
  rw [log_div hb'.ne' (mul_pos hτ hg).ne',log_mul hτ.ne' hg.ne'] at hcost
  rw [log_div hb'.ne' hτ.ne',inv_div]
  have he : (g⁻¹-τ/b)*b=b/g-τ := by field_simp
  rw [he]
  linarith

theorem exists_safeCut (τ : ℝ) {g : ℝ} (hg : 0<g) : ∃ b, safeCut τ g b := by
  let u:=2*g
  have hu : g<u := by dsimp [u];linarith
  have hp : 0<g⁻¹-u⁻¹ := sub_pos.mpr ((inv_lt_inv₀ (hg.trans hu) hg).mpr hu)
  exact ⟨(2-τ*(log g-log u))/(g⁻¹-u⁻¹),u,hu,by rw [mul_div_cancel₀ _ hp.ne'];linarith⟩

theorem scalar_le_cut {τ g b s : ℝ} (hτ : 0<τ) (hg : 0<g) (hs : safeCut τ g b)
    (h : jointAccept id (scalar g) τ 1 (scalar s)) : s≤b := by
  obtain ⟨u,hu,hcut⟩:=hs
  obtain ⟨T,hT,hST,hc⟩:=h
  let V:=τ⁻¹ • T
  have hV : V.PosDef := hT.smul (inv_pos.mpr hτ)
  have he : τ • V=T := by simp [V,smul_smul,hτ.ne']
  have hl:=mul_le_mul_of_nonneg_left (score_le_rate (G := scalar g) (scalar_pd (hg.trans hu)) hV) hτ.le
  rw [← cost_scale hV hτ,he] at hl
  have hdiag:0≤s-T () () := hST.diag_nonneg (i := ())
  have hd : τ*score (scalar g) (scalar u) V=(τ*(log g-log u)+(g⁻¹-u⁻¹)*T () ())/2 := by
    simp [score,V,scalar,Matrix.det_unique,Matrix.trace,Matrix.mul_apply,Ring.inverse_eq_inv]
    field_simp
    ring
  rw [hd] at hl
  have hh : ((scalar g).submatrix id id)⁻¹*(scalar s-T).submatrix id id=(scalar g)⁻¹*(scalar s-T) := rfl
  rw [hh] at hc
  change _+((_*(scalar s-T)).trace)/2≤1 at hc
  have hp : ((scalar g)⁻¹*(scalar s-T)).trace=g⁻¹*(s-T () ()) := by
    simp [scalar,Matrix.trace,Matrix.mul_apply,Ring.inverse_eq_inv]
  rw [hp] at hc
  have hu' : 0<u⁻¹ := inv_pos.mpr (hg.trans hu)
  have hsl : 0<g⁻¹-u⁻¹ := sub_pos.mpr ((inv_lt_inv₀ (hg.trans hu) hg).mpr hu)
  by_contra! hsb
  nlinarith [mul_pos (sub_pos.mpr hsb) hsl,mul_nonneg hu'.le hdiag]

def shrink (τ v Q : ℝ) := min (1/Q) (τ/v)

theorem shrink_spec {τ v Q : ℝ} (hτ : 0<τ) (hv : 0<v) (hQ : 0<Q) :
    0<shrink τ v Q ∧ shrink τ v Q*v≤τ ∧ shrink τ v Q*Q≤1 :=
  ⟨lt_min (div_pos one_pos hQ) (div_pos hτ hv),(le_div_iff₀ hv).mp (min_le_right ..),
    (le_div_iff₀ hQ).mp (min_le_left ..)⟩

theorem tendsto_shrink {τ : ℝ} (hτ : 0<τ) {v Q : ℕ→ℝ}
    (hv : Tendsto v atTop (𝓝 τ)) (hQ : Tendsto Q atTop (𝓝 1)) :
    Tendsto (fun n=>shrink τ (v n) (Q n)) atTop (𝓝 1) := by
  have hr:= (tendsto_const_nhds (x := (1:ℝ))).div hQ one_ne_zero
  have ht:= (tendsto_const_nhds (x := τ)).div hv hτ.ne'
  simpa only [shrink,Pi.div_apply,one_div_one,div_self hτ.ne',min_self] using hr.min ht

end
end ConfidenceBalls.MultiGaussian
