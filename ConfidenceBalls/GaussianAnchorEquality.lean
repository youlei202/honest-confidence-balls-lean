module

public import ConfidenceBalls.GaussianScalarEscape

/-! Equality at the trusted radial bound fixes the entire trusted column of
the joint Gram. A nonzero trusted-diagnostic covariance therefore makes
the Schur complement strictly smaller at every finite nominal Gram. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem contrast_scalar (S : Matrix ι ι ℝ) (w : ι→ℝ) :
    replicateRow Unit w*S*(replicateRow Unit w)ᵀ=scalar (Gram.loss S w) := by
  ext i j;cases i;cases j
  change (∑k,(∑l,w l*S l k)*w k)=∑l,w l*∑k,S l k*w k
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

omit [DecidableEq ι] [Fintype ι] in
private theorem contrast_injective {w : ι→ℝ} (hw : w≠0) : Function.Injective (replicateRow Unit w).vecMul := by
  obtain ⟨j,hj⟩:=Function.ne_iff.mp hw
  change w j≠0 at hj
  intro x y he
  have hh:=congrFun he j
  change (∑r : Unit,x r*w j)=∑r : Unit,y r*w j at hh
  rw [Fintype.sum_unique,Fintype.sum_unique] at hh
  funext k;cases k;exact mul_right_cancel₀ hj hh

theorem central_upper_matrix {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) {τ : ℝ} (hτ : 0<τ)
    (hc : wishartCost τ G T≤1) : (Radial.upperRadius τ 0 1•G-T).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨(hG.isHermitian.smul (by rfl)).sub hT.isHermitian,?_⟩
  intro w
  rw [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  change 0≤Radial.upperRadius τ 0 1*Gram.loss G w-Gram.loss T w
  by_cases hw : w=0
  · simp [hw,Gram.loss]
  have hg:=Gram.loss_pos hG hw
  have ht:=Gram.loss_pos hT hw
  have h:=cost_contrast hG hT (replicateRow Unit w) (contrast_injective hw) hτ
  rw [contrast_scalar,contrast_scalar] at h
  have hj : jointAccept id (scalar (Gram.loss G w)) τ 1 (scalar (Gram.loss T w)) := by
    refine ⟨_,scalar_pd ht,by rw [sub_self];exact Matrix.PosSemidef.zero,?_⟩
    simpa using h.trans hc
  exact sub_nonneg.mpr (scalar_le_cut hτ hg (root_safe hτ hg) hj)

theorem scalar_anchor_equality {τ g t s : ℝ} (hτ : 0<τ) (hg : 0<g) (ht : 0<t)
    (hs : s=Radial.upperRadius τ 0 1*g) (hst : 0≤s-t)
    (hc : wishartCost τ (scalar g) (scalar t)+g⁻¹*(s-t)/2≤1) : s=t := by
  obtain ⟨u,hu,hcut⟩:=root_safe hτ hg
  rw [← hs] at hcut
  let V:=τ⁻¹•scalar t
  have hp : V.PosDef:=(scalar_pd ht).smul (inv_pos.mpr hτ)
  have he : τ•V=scalar t:=by simp [V,smul_smul,hτ.ne']
  have hl:=mul_le_mul_of_nonneg_left (score_le_rate (G:=scalar g) (scalar_pd (hg.trans hu)) hp) hτ.le
  rw [← cost_scale hp hτ,he] at hl
  have hd : τ*score (scalar g) (scalar u) V=(τ*(log g-log u)+(g⁻¹-u⁻¹)*t)/2 := by
    simp [score,V,MultiGaussian.scalar,Matrix.det_unique,Matrix.trace,Matrix.mul_apply,Ring.inverse_eq_inv]
    field_simp
    ring
  rw [hd] at hl
  by_contra hn
  have hpos : 0<u⁻¹*(s-t):=mul_pos (inv_pos.mpr (hg.trans hu)) (lt_of_le_of_ne hst (sub_ne_zero.mpr hn).symm)
  linarith only [hcut,hc,hl,hpos]

theorem psd_null_column {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {j : ι} (hz : S j j=0) (k : ι) : S k j=0 := by
  let e : ι→ℝ:=Pi.single j 1
  have h : star e ⬝ᵥ S*ᵥe=0:=by simpa [e] using hz
  have hh:=congrFun (hS.dotProduct_mulVec_zero_iff.mp h) k
  simpa [e] using hh

theorem anchor_column {G S : Full ι} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ)
    (hj : jointAccept (anchorOnly ι) G τ 1 S) (he : S none none=configurationBound G τ)
    (k : Option ι) : S k none=Radial.upperRadius τ 0 1*G k none := by
  obtain ⟨T,hT,hinc,hcost⟩:=hj
  rw [anchor_penalty] at hcost
  have hp : (S-T) none none≥0:=hinc.diag_nonneg
  have hc : wishartCost τ G T≤1:=by linarith only [hcost,div_nonneg (mul_nonneg (inv_nonneg.mpr (hG.diag_pos (i:=none)).le) hp) (by norm_num : (0:ℝ)≤2)]
  let W:=replicateRow Unit (Pi.single (none:Option ι) (1:ℝ))
  have hi : Function.Injective W.vecMul:=contrast_injective (by simp)
  have hd:=cost_contrast hG hT W hi hτ
  have hW (Z : Full ι) : W*Z*Wᵀ=scalar (Z none none):=by
    change replicateRow Unit _*Z*_=_;rw [contrast_scalar];simp [Gram.loss]
  rw [hW,hW] at hd
  have Eq : S none none=T none none:=scalar_anchor_equality hτ hG.diag_pos hT.diag_pos he hp
    ((add_le_add hd le_rfl).trans hcost)
  have h1:=psd_null_column hinc (by change S none none-T none none=0;rw [Eq,sub_self]) k
  have hM:=central_upper_matrix hG hT hτ hc
  have h2:=psd_null_column hM (j:=none) (by change Radial.upperRadius τ 0 1*G none none-T none none=0;exact sub_eq_zero.mpr (he.symm.trans Eq)) k
  change S k none-T k none=0 at h1
  change Radial.upperRadius τ 0 1*G k none-T k none=0 at h2
  linarith

theorem finite_scalar_strict {G : Full Unit} (hG : G.PosDef) (hwhite : diag G=1)
    (hk : G (some ()) none≠0) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) :
    configurationValue G τ (oneGram b)<configurationBound G τ := by
  have hp : (oneGram b).PosSemidef:=Matrix.PosSemidef.diagonal (fun _=>hb)
  obtain ⟨⟨S,hj,_,he⟩,_⟩:=attained_configuration hG hwhite hτ hp
  have hS : S.PosDef:=by obtain ⟨T,ht,hi,_⟩:=hj;simpa only [add_sub_cancel] using ht.add_posSemidef hi
  let x:=S (some ()) (some ())
  have hx : 0<x:=hS.diag_pos
  have hd : diag S=oneGram x:=by ext i j;cases i;cases j;rfl
  have hcap:=configuration_cap hG hτ hj
  rw [← he,scalar_fiber hx.ne' hd]
  rcases hcap.lt_or_eq with hs|hs
  · exact (sub_le_self _ (div_nonneg (sq_nonneg _) hx.le)).trans_lt hs
  · have hh:=anchor_column hG hτ hj hs (some ())
    have hq : 0<Radial.upperRadius τ 0 1:=hτ.trans (by simpa only [add_zero] using Radial.upper_gt_mean hτ (k:=0) le_rfl (u:=1) zero_lt_one)
    rw [hs,hh]
    exact sub_lt_self _ (div_pos (sq_pos_of_ne_zero (mul_ne_zero hq.ne' hk)) hx)

end
end ConfidenceBalls.MultiFace
