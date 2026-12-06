module

public import ConfidenceBalls.GaussianAnchorTilt

/-! With one unrestricted diagnostic, a diverging bias exhausts the
trusted-study bound. A central tilt in the anchor direction and an
additional diagnostic mean give an explicit feasible Gram at each
sufficiently large nominal squared bias. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

def oneGram (b : ℝ) : Matrix Unit Unit ℝ:=diagonal (fun _=>b)

theorem one_gram_inv {b : ℝ} (hb : b≠0) : (oneGram b)⁻¹=oneGram b⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext i j;cases i;cases j;simp [oneGram,Matrix.mul_apply,hb]

theorem scalar_fiber {S : Full Unit} {h : ℝ} (hh : h≠0) (hd : diag S=oneGram h) :
    Fiber.value (diag S) (pt S)=S none none-(S (some ()) none)^2/h := by
  rw [Fiber.value,hd,one_gram_inv hh]
  simp [Gram.loss,Matrix.mulVec,dotProduct,pt,oneGram]
  ring

theorem scalar_typical {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) :
    diagnosticAccept τ 1 (oneGram (τ+b)) (oneGram b) := by
  let M : Matrix Unit Unit ℝ:=fun _ _=>√b
  have hm : Mᵀ*M=oneGram b:=by
    ext i j;cases i;cases j
    change (∑_ : Unit,√b*√b)=b
    rw [Fintype.sum_unique,← sq,sq_sqrt hb]
  apply diagnostic_of_orbit (η:=Unit)
  refine ⟨τ•1,M,M,Matrix.PosDef.one.smul hτ,?_,hm,?_⟩
  · rw [hm];ext i j;cases i;cases j;simp [oneGram,Matrix.smul_apply,smul_eq_mul,add_comm]
  · simp [cost_scale Matrix.PosDef.one hτ,divergence_self Matrix.PosDef.one,Gram.loss,dotProduct]

theorem scalar_escape_witness {G : Full Unit} (hG : G.PosDef) (hwhite : diag G=1)
    {τ : ℝ} (hτ : 0<τ) :
    ∃ k c : ℝ,0≤k ∧ ∀b≥k, configurationBound G τ-c^2/(τ+b)≤configurationValue G τ (oneGram b) := by
  let v:=Radial.upperParam τ 0 1
  let s:=G none none
  let a:=(v-1)/s
  let t:=G (some ()) none
  let k:=τ*(a*t^2)
  let T:=τ•coordinateTilt G none v
  let c:=T (some ()) none
  have hv:=Radial.upper_spec hτ (k:=0) le_rfl (u:=1) zero_lt_one
  change 1<v ∧ _ at hv
  have hs : 0<s:=hG.diag_pos
  have ha : 0≤a:=div_nonneg (sub_nonneg.mpr hv.1.le) hs.le
  have hk : 0≤k:=mul_nonneg hτ.le (mul_nonneg ha (sq_nonneg _))
  have hd : G (some ()) (some ())=1:=by
    have hh:=congrArg (fun V : Matrix Unit Unit ℝ=>V () ()) hwhite
    simpa only [diag,Matrix.submatrix_apply,Matrix.one_apply_eq] using hh
  have hD : T (some ()) (some ())=τ+k:=by
    change τ*(G (some ()) (some ())+a*(t*t))=τ+k
    rw [hd];dsimp only [k];ring
  have hA : T none none=configurationBound G τ:=by
    change τ*(s+a*(s*s))=Radial.upperRadius τ 0 1*s
    have hq : Radial.upperRadius τ 0 1=τ*v:=by simp [Radial.upperRadius,Radial.radiusAt,v]
    rw [hq]
    have he : a*s=v-1:=div_mul_cancel₀ _ hs.ne'
    nlinarith only [congrArg (fun x : ℝ=>τ*s*x) he]
  have hT : T.PosDef:=(coordinate_tilt_pos hG none hv.1.le).smul hτ
  have hj : jointAccept (anchorOnly Unit) G τ 1 T := by
    refine ⟨T,hT,by rw [sub_self];exact Matrix.PosSemidef.zero,?_⟩
    rw [anchor_penalty,sub_self,Matrix.zero_apply,mul_zero,zero_div,add_zero]
    exact (unit_tilt_budget hG none hτ).le
  refine ⟨k,c,hk,?_⟩
  intro b hb
  let M : Matrix Unit Unit ℝ:=fun _ _=>√(b-k)
  let S:=T+freeGram M
  have hsD : diag S=oneGram (τ+b):=by
    ext i j;cases i;cases j
    change T (some ()) (some ())+(Mᵀ*M) () ()=(oneGram (τ+b)) () ()
    rw [hD]
    change τ+k+(∑_ : Unit,√(b-k)*√(b-k))=τ+b
    rw [Fintype.sum_unique,← sq,sq_sqrt (sub_nonneg.mpr hb)];ring
  have hsA : S none none=configurationBound G τ:=by
    change T none none+freeGram M none none=_
    rw [free_at_anchor,add_zero,hA]
  have hsC : S (some ()) none=c:=by
    change T (some ()) none+freeGram M (some ()) none=T (some ()) none
    simp [freeGram,freeRows,Matrix.mul_apply]
  have hvS : Fiber.value (diag S) (pt S)=configurationBound G τ-c^2/(τ+b):=by
    rw [scalar_fiber (hτ.trans_le (le_add_of_nonneg_right (hk.trans hb))).ne' hsD,hsA,hsC]
  apply le_csSup ⟨_,configuration_bounded hG hτ _⟩ (mem_insert_of_mem _ ?_)
  exact ⟨S,add_free_closed M hj,hsD ▸ scalar_typical hτ (hk.trans hb),hvS⟩

theorem scalar_profile_at_infinity {G : Full Unit} (hG : G.PosDef) (hwhite : diag G=1)
    {τ : ℝ} (hτ : 0<τ) :
    Tendsto (fun b=>configurationValue G τ (oneGram b)) atTop (𝓝 (configurationBound G τ)) := by
  obtain ⟨k,c,_,hw⟩:=scalar_escape_witness hG hwhite hτ
  have hg : Tendsto (fun b : ℝ=>τ+b) atTop atTop:=tendsto_atTop_add_const_left _ τ tendsto_id
  have hzero : Tendsto (fun b : ℝ=>c^2/(τ+b)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hg
  have hlim:=(tendsto_const_nhds (x:=configurationBound G τ)).sub hzero
  rw [sub_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    ((eventually_ge_atTop k).mono (fun b hb=>hw b hb))
    (Eventually.of_forall (fun b=>configuration_le_cap hG hτ (oneGram b)))

end
end ConfidenceBalls.MultiFace
