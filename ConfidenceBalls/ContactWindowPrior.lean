module

public import ConfidenceBalls.ContactJumpContinuityRate
public import ConfidenceBalls.GaussianLabelRegimes

/-! A Gaussian prior on the single free mean column realizes the profiled
cost at each positive definite full or diagnostic Gram. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MultiGaussian MultiFace TraceGaussian
open scoped Matrix Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

def priorVariance (v : ℝ) (G H : Matrix ι ι ℝ) (e : ι→ℝ) := freeLength v G H e/v

theorem det_add_spike {G : Matrix ι ι ℝ} (hG : G.PosDef) (q : ℝ) (e : ι→ℝ) :
    (G+spike q e).det=G.det*(1+q*Gram.loss G⁻¹ e) := by
  let p:=G⁻¹*ᵥe
  have hh : G*(1+vecMulVec (q • p) e)=G+spike q e := by
    rw [Matrix.mul_add,mul_one,mul_vecMulVec,mulVec_smul,show G*ᵥp=e from Gram.solve hG _,smul_vecMulVec];rfl
  rw [←hh,det_mul,vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,smul_eq_mul]
  rfl

theorem inverse_add_spike {G : Matrix ι ι ℝ} (hG : G.PosDef) {q : ℝ} (hq : 0≤q) (e : ι→ℝ) :
    (G+spike q e)⁻¹=G⁻¹-spike (q/(1+q*Gram.loss G⁻¹ e)) (G⁻¹*ᵥe) := by
  let p:=G⁻¹*ᵥe
  let g:=Gram.loss G⁻¹ e
  let c:=q/(1+q*g)
  have he : 0<1+q*g:=add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq (Gram.loss_nonneg hG.inv.posSemidef _))
  have hs : e ᵥ* G⁻¹=p := by rw [←Matrix.mulVec_transpose,hG.inv.isHermitian.isSymm.eq]
  have hw : c*(1+q*g)=q := div_mul_cancel₀ _ he.ne'
  have het : (G+q • vecMulVec e e)*ᵥp=(1+q*g) • e := by
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,Gram.solve hG,vecMulVec_mulVec]
    funext j
    change e j+q*(e j*g)=(1+q*g)*e j
    ring
  apply Matrix.inv_eq_right_inv
  change (G+q • vecMulVec e e)*(G⁻¹-c • vecMulVec p p)=1
  rw [Matrix.mul_sub,Matrix.add_mul,Matrix.smul_mul,vecMulVec_mul,hs,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
    Matrix.mul_smul,mul_vecMulVec,het,smul_vecMulVec,smul_smul,hw,add_sub_cancel_right]

private theorem free_parameters {v : ℝ} {G H : Matrix ι ι ℝ} (hG : G.PosDef) {e : ι→ℝ} (he : e≠0) :
    freeRoot v G H e=v+freeLength v G H e*Gram.loss G⁻¹ e := by
  let t:=signal G H e
  let g:=Gram.loss G⁻¹ e
  have hg : 0<g:=Gram.loss_pos hG.inv he
  change max v (t/g)=v+max 0 ((t-v*g)/g^2)*g
  rcases le_total t (v*g) with hh|hh
  · rw [max_eq_left ((div_le_iff₀ hg).mpr hh),max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)),zero_mul,add_zero]
  · rw [max_eq_right ((le_div_iff₀ hg).mpr hh),max_eq_right (div_nonneg (by linarith) (sq_nonneg _))]
    field_simp;ring

theorem free_gaussian_parameters {v : ℝ} (hv : 0<v) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {e : ι→ℝ} (he : e≠0) :
    let b:=freeLength v G H e
    let k:=freeRoot v G H e
    let q:=priorVariance v G H e
    let P:=v • H⁻¹
    let W:=dualPrecision v b k H (G⁻¹*ᵥe)
    0≤q ∧ dualNormal G W=dualNormal (G+spike q e) P ∧
      log W.det+log G.det=log P.det+log (G+spike q e).det := by
  dsimp only
  let b:=freeLength v G H e
  let k:=freeRoot v G H e
  let q:=b/v
  let g:=Gram.loss G⁻¹ e
  let p:=G⁻¹*ᵥe
  let z:=Gram.loss H p
  let P:=v • H⁻¹
  have hP : P.PosDef:=hH.inv.smul hv
  obtain ⟨hk,hb,hroot,_,_⟩:=freeRoot_spec hv hG hH he
  change 0<k at hk
  change 0≤b at hb
  change k^2=v*k+b*z at hroot
  have hq : 0≤q:=div_nonneg hb hv.le
  have h1q : 0<1+q*g:=add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq (Gram.loss_nonneg hG.inv.posSemidef _))
  have hkv : k=v+b*g:=free_parameters hG he
  have eqk : k=v*(1+q*g) := by change k=v*(1+(b/v)*g);rw [hkv];field_simp
  have eqb : b/k=q/(1+q*g) := by rw [eqk,div_mul_eq_div_div]
  have hi : P⁻¹=v⁻¹ • H := by
    apply Matrix.inv_eq_right_inv
    simp [P,smul_smul,hv.ne',nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne')]
  have hez : Gram.loss P⁻¹ p=v⁻¹*z := by rw [hi];simp only [Gram.loss,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,z]
  have ed : (dualPrecision v b k H p).det=P.det*(1+q*g) := by
    change (P+spike (b/k) p).det=_
    rw [det_add_spike hP,hez,←div_eq_inv_mul]
    congr 1
    have hh : 1+ b/k*(z/v)=k/v := by field_simp;linear_combination -hroot
    rw [hh,eqk];field_simp
  refine ⟨hq,?_,?_⟩
  · change dualNormal G (dualPrecision v b k H p)=dualNormal (G+spike q e) P
    unfold dualNormal dualPrecision
    rw [inverse_add_spike hG hq e]
    rw [eqb];unfold spike;dsimp only [P,p,g];abel
  · change log (dualPrecision v b k H p).det+log G.det=log P.det+log (G+spike q e).det
    rw [ed,det_add_spike hG,log_mul hP.det_pos.ne' h1q.ne',log_mul hG.det_pos.ne' h1q.ne'];ring

theorem free_gaussian_cost (a : η) {v : ℝ} (hv : 0<v) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {e : ι→ℝ} (he : e≠0) :
    freeRate η v G e H=wishartCost v (G+spike (priorVariance v G H e) e) H := by
  let b:=freeLength v G H e
  let k:=freeRoot v G H e
  let W:=dualPrecision v b k H (G⁻¹*ᵥe)
  let P:=v • H⁻¹
  let F:=G+spike (priorVariance v G H e) e
  obtain ⟨hk,hb,hr,_,hzero⟩:=freeRoot_spec hv hG hH he
  obtain ⟨hc,hn,_⟩:=rank_support_at a hG hH hv hb hk e hr
  change rankRate η v G e b H=(dualNormal G W*H).trace-(v*centralCoeff G W⁻¹+b*biasCoeff G W⁻¹ e) at hc
  change biasCoeff G W⁻¹ e=(signal G H e/k-Gram.loss G⁻¹ e)/2 at hn
  change b*lengthNormal k G H e=0 at hzero
  have hb' : b*biasCoeff G W⁻¹ e=0 := by rw [hn];unfold lengthNormal at hzero;linarith
  obtain ⟨_,hA,hl⟩:=free_gaussian_parameters hv hG hH he
  change dualNormal G W=dualNormal F P at hA
  change log W.det+log G.det=log P.det+log F.det at hl
  have hPlog : log P.det=(Fintype.card ι:ℝ)*log v-log H.det := by
    rw [show P.det=v^Fintype.card ι*H⁻¹.det from det_smul _ _,log_mul (pow_ne_zero _ hv.ne') hH.inv.det_pos.ne',log_pow,
      Matrix.det_nonsing_inv,Ring.inverse_eq_inv',log_inv];ring
  rw [(free_affine_support a hv hG hH he).1,hc,hb',add_zero,hA,centralCoeff,Matrix.det_nonsing_inv,Ring.inverse_eq_inv',log_inv]
  change (dualNormal F P*H).trace-v*((-log W.det-log G.det)/2)=wishartCost v F H
  simp only [dualNormal,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Matrix.sub_mul,Matrix.trace_sub,
    P,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),Matrix.trace_one,wishartCost]
  rw [hPlog] at hl
  linear_combination (v/2)*hl

end
end ConfidenceBalls.Contact
