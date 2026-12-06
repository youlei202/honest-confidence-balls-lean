module

public import ConfidenceBalls.GaussianOrbitClosedLower

/-! Convexity of the entire joint feasible set with a single promised
face. It justifies using a Schur complement at a single study Gram. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
theorem mix_posdef {T V : Matrix ι ι ℝ} (hT : T.PosDef) (hV : V.PosDef)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) : (a•T+b•V).PosDef := by
  rcases ha.eq_or_lt with rfl|h
  · have hb1 : b=1:=by simpa using hab
    simpa only [zero_smul,zero_add,hb1,one_smul] using hV
  · exact (hT.smul h).add_posSemidef (hV.posSemidef.smul hb)

theorem divergence_mix {G T V : Matrix ι ι ℝ} (hT : T.PosDef) (hV : V.PosDef)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    divergence G (a•T+b•V)≤a*divergence G T+b*divergence G V := by
  have hh:=mix_posdef hT hV ha hb hab
  rw [← score_self hh,score_affine _ _ _ _ hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (score_le_rate hh hT) ha)
    (mul_le_mul_of_nonneg_left (score_le_rate hh hV) hb)

theorem cost_mix {G T V : Matrix ι ι ℝ} (hT : T.PosDef) (hV : V.PosDef)
    {τ a b : ℝ} (hτ : 0<τ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    wishartCost τ G (a•T+b•V)≤a*wishartCost τ G T+b*wishartCost τ G V := by
  let U:=τ⁻¹•T
  let W:=τ⁻¹•V
  have hU : U.PosDef:=hT.smul (inv_pos.mpr hτ)
  have hW : W.PosDef:=hV.smul (inv_pos.mpr hτ)
  have h1 : τ•U=T:=by simp [U,smul_smul,hτ.ne']
  have h2 : τ•W=V:=by simp [W,smul_smul,hτ.ne']
  have h3 : τ•(a•U+b•W)=a•T+b•V:=by rw [smul_add,smul_comm τ a,smul_comm τ b,h1,h2]
  rw [← h3,cost_scale (mix_posdef hU hW ha hb hab) hτ,← h1,← h2,cost_scale hU hτ,cost_scale hW hτ]
  linarith [mul_le_mul_of_nonneg_left (divergence_mix (G := G) hU hW ha hb hab) hτ.le]

theorem convex_joint (f : κ→ι) (G : Matrix ι ι ℝ) {τ : ℝ} (hτ : 0<τ) (c : ℝ) :
    Convex ℝ {S : Matrix ι ι ℝ | jointAccept f G τ c S} := by
  rintro S ⟨T,ht,hs,hc⟩ W ⟨V,hv,hw,hd⟩ a b ha hb hab
  let D:=a•(S-T)+b•(W-V)
  have he : a•S+b•W-(a•T+b•V)=D:=by dsimp only [D];simp only [smul_sub];abel
  have hp : D.PosSemidef:=(hs.smul ha).add (hw.smul hb)
  refine ⟨a•T+b•V,mix_posdef ht hv ha hb hab,he ▸ hp,?_⟩
  rw [he]
  have hD : D.submatrix f f=a•(S-T).submatrix f f+b•(W-V).submatrix f f:=rfl
  rw [hD,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,
    smul_eq_mul,smul_eq_mul]
  have hh:=cost_mix (G := G) ht hv hτ ha hb hab
  have hbnd:=add_le_add (mul_le_mul_of_nonneg_left hc ha) (mul_le_mul_of_nonneg_left hd hb)
  rw [← add_mul,hab,one_mul] at hbnd
  linarith

end
end ConfidenceBalls.MultiFace
