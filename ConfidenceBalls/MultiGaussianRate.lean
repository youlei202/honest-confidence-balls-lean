module

public import ConfidenceBalls.MultiGaussianFaces

/-! Convexity, closed sublevels and a deterministic transfer to the exact
unit budget for the Gaussian trace-log-determinant cost. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem divergence_nonneg {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) :
    0≤divergence G T := by
  by_contra! h
  obtain ⟨b,hb,hb'⟩:=local_exponent hG hT (by linarith : 0< -(divergence G T)/2)
  obtain ⟨n,hn⟩:=hb' b hb le_rfl
  have hh:=((hn (n+1) (by omega)).1).trans measureReal_le_one
  rw [← exp_zero] at hh
  have hn' : 0<((n+1:ℕ):ℝ) := by positivity
  exact (not_lt_of_ge (exp_le_exp.mp hh)) (by nlinarith [mul_neg_of_pos_of_neg hn' h])

theorem divergence_self {G : Matrix ι ι ℝ} (hG : G.PosDef) : divergence G G=0 := by
  rw [divergence,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),Matrix.trace_one];ring

theorem score_le_rate {G U T : Matrix ι ι ℝ} (hU : U.PosDef) (hT : T.PosDef) :
    score G U T≤divergence G T := by
  have hd:=divergence_nonneg hU hT
  rw [divergence] at hd
  rw [score,divergence,Matrix.sub_mul,Matrix.trace_sub]
  linarith

theorem cost_nonneg {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) {a : ℝ} (ha : 0<a) :
    0≤wishartCost a G T := by
  let V := a⁻¹ • T
  have hv : V.PosDef := hT.smul (inv_pos.mpr ha)
  have he : a • V=T := by simp [V,smul_smul,ha.ne']
  rw [← he,cost_scale hv ha]
  exact mul_nonneg ha.le (divergence_nonneg hG hv)

theorem score_affine (G U X Y : Matrix ι ι ℝ) {a b : ℝ} (hab : a+b=1) :
    score G U (a • X+b • Y)=a*score G U X+b*score G U Y := by
  simp only [score,Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  linear_combination -(log G.det-log U.det)*hab/2

theorem rate_interpolate {G V : Matrix ι ι ℝ} (hG : G.PosDef) (hV : V.PosDef)
    {t : ℝ} (ht : 0<t) (ht' : t≤1) :
    divergence G (t • V+(1-t) • G)≤t*divergence G V := by
  let H := t • V+(1-t) • G
  have hp : H.PosDef := (hV.smul ht).add_posSemidef (hG.posSemidef.smul (sub_nonneg.mpr ht'))
  change divergence G H≤_
  rw [← score_self hp]
  change score G H (t • V+(1-t) • G)≤_
  rw [score_affine _ _ _ _ (by ring)]
  have hs := mul_le_mul_of_nonneg_left (score_le_rate (G := G) hp hV) ht.le
  have hs' := mul_le_mul_of_nonneg_left (score_le_rate (G := G) hp hG) (sub_nonneg.mpr ht')
  rw [divergence_self hG,mul_zero] at hs'
  linarith

/-- Adding a common fraction of the central covariance and rescaling
the entire Gram transfers the actual finite dimension parameter to τ. -/
theorem cost_transfer {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef)
    {v τ p : ℝ} (hv : 0<v) (hτ : 0<τ) (hp : 0<p) (hvt : p*v≤τ) :
    wishartCost τ G (p • T+(τ-p*v) • G) ≤ p*wishartCost v G T := by
  let t:=p*v/τ
  let V:=v⁻¹ • T
  have ht : 0<t := div_pos (mul_pos hp hv) hτ
  have ht' : t≤1 := (div_le_one hτ).mpr hvt
  have hV : V.PosDef := hT.smul (inv_pos.mpr hv)
  have he : v • V=T := by simp [V,smul_smul,hv.ne']
  have hs : (t • V+(1-t) • G).PosDef :=
    (hV.smul ht).add_posSemidef (hG.posSemidef.smul (sub_nonneg.mpr ht'))
  have hx : τ • (t • V+(1-t) • G)=p • T+(τ-p*v) • G := by
    rw [smul_add]
    congr 1
    · rw [smul_smul,show τ*t=p*v by dsimp [t];field_simp,mul_smul,he]
    · rw [smul_smul,show τ*(1-t)=τ-p*v by dsimp [t];field_simp]
  rw [← hx,cost_scale hs hτ,← he,cost_scale hV hv]
  calc
    _ ≤ τ*(t*divergence G V) := mul_le_mul_of_nonneg_left (rate_interpolate hG hV ht ht') hτ.le
    _ = _ := by dsimp [t];field_simp

theorem joint_transfer {G S : Matrix ι ι ℝ} (hG : G.PosDef) (f : κ→ι)
    {v τ p Q : ℝ} (hv : 0<v) (hτ : 0<τ) (hp : 0<p) (hvt : p*v≤τ) (hQ : p*Q≤1)
    (h : jointAccept f G v Q S) : jointAccept f G τ 1 (p • S+(τ-p*v) • G) := by
  obtain ⟨T,hT,hST,hc⟩:=h
  have hh : (p • T+(τ-p*v) • G).PosDef :=
    (hT.smul hp).add_posSemidef (hG.posSemidef.smul (sub_nonneg.mpr hvt))
  have hs : (p • S+(τ-p*v) • G)-(p • T+(τ-p*v) • G)=p • (S-T) := by rw [smul_sub];abel
  refine ⟨_,hh,hs ▸ hST.smul hp.le,?_⟩
  rw [hs]
  have hsub : (p • (S-T)).submatrix f f=p • ((S-T).submatrix f f) := rfl
  rw [hsub,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  have hrate := cost_transfer hG hT hv hτ hp hvt
  nlinarith [mul_le_mul_of_nonneg_left hc hp.le]

end
end ConfidenceBalls.MultiGaussian
