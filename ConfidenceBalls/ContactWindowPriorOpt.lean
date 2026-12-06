module

public import ConfidenceBalls.ContactWindowPrior

/-! The free-column prior variance is uniquely optimal, including when
the optimum is zero. Its optimality applies to full reliability faces. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MultiGaussian MultiFace TraceGaussian
open scoped Matrix Topology

noncomputable section

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]

theorem wishart_spike {G : Matrix ι ι ℝ} (hG : G.PosDef) (H : Matrix ι ι ℝ) (v : ℝ)
    {q : ℝ} (hq : 0≤q) (e : ι→ℝ) :
    wishartCost v (G+spike q e) H=wishartCost v G H+
      (v*log (1+q*Gram.loss G⁻¹ e)-q/(1+q*Gram.loss G⁻¹ e)*signal G H e)/2 := by
  let g:=Gram.loss G⁻¹ e
  have hp : 0<1+q*g:=add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq (Gram.loss_nonneg hG.inv.posSemidef _))
  unfold wishartCost
  rw [det_add_spike hG,log_mul hG.det_pos.ne' hp.ne',inverse_add_spike hG hq]
  simp only [Matrix.sub_mul,Matrix.trace_sub,spike,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  have hh (p : ι→ℝ) : (vecMulVec p p*H).trace=Gram.loss H p := by
    rw [Matrix.trace_mul_comm,mul_vecMulVec,trace_vecMulVec]
    exact dotProduct_comm _ _
  rw [hh];unfold signal;ring

private theorem scale_unique {u h : ℝ} (hh : 1≤h) (hne : h≠max 1 u) :
    log (max 1 u)+u/(max 1 u)<log h+u/h := by
  have hp : 0<h:=zero_lt_one.trans_le hh
  rcases le_total u 1 with hu|hu
  · rw [max_eq_left hu] at hne ⊢
    have hni : h⁻¹≠1:=by simpa using hne
    have hl:=log_lt_sub_one_of_pos (inv_pos.mpr hp) hni
    rw [log_inv] at hl
    have hz : 0≤1-h⁻¹:=sub_nonneg.mpr (inv_le_one_of_one_le₀ hh)
    have hm:=mul_nonneg (sub_nonneg.mpr hu) hz
    rw [log_one,zero_add,div_one,div_eq_mul_inv]
    linarith
  · rw [max_eq_right hu] at hne ⊢
    have hpu := zero_lt_one.trans_le hu
    have hni : u/h≠1:=by intro he;exact hne ((div_eq_one_iff_eq hp.ne').mp he).symm
    have hl:=log_lt_sub_one_of_pos (div_pos hpu hp) hni
    rw [log_div hpu.ne' hp.ne'] at hl
    rw [div_self hpu.ne'];linarith

theorem prior_cost_strict {v : ℝ} (hv : 0<v) {G H : Matrix ι ι ℝ} (hG : G.PosDef) {e : ι→ℝ} (he : e≠0)
    {q : ℝ} (hq : 0≤q) (hne : q≠priorVariance v G H e) :
    wishartCost v (G+spike (priorVariance v G H e) e) H<wishartCost v (G+spike q e) H := by
  let g:=Gram.loss G⁻¹ e
  let t:=signal G H e
  let u:=t/(v*g)
  let a:=priorVariance v G H e
  have hg : 0<g:=Gram.loss_pos hG.inv he
  have ha : 0≤a:=div_nonneg (le_max_left ..) hv.le
  have hh : 1≤1+q*g:=le_add_of_nonneg_right (mul_nonneg hq hg.le)
  have hc : 1+a*g=max 1 u := by
    change 1+(max 0 ((t-v*g)/g^2))/v*g=max 1 (t/(v*g))
    rcases le_total t (v*g) with h|h
    · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)),
        max_eq_left ((div_le_one (mul_pos hv hg)).mpr h),zero_div,zero_mul,add_zero]
    · rw [max_eq_right (div_nonneg (sub_nonneg.mpr h) (sq_nonneg _)),max_eq_right ((one_le_div (mul_pos hv hg)).mpr h)]
      field_simp;ring
  have ne' : 1+q*g≠max 1 u := by rw [←hc];intro hh;exact hne (mul_right_cancel₀ hg.ne' (add_left_cancel hh))
  have hs:=scale_unique (u:=u) hh ne'
  rw [←hc] at hs
  have hh' (x : ℝ) (hx : 0≤x) :
      v*log (1+x*g)-x/(1+x*g)*t=v*(log (1+x*g)+u/(1+x*g))-v*u := by
    have hj : 0<1+x*g:=add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx hg.le)
    dsimp only [u];field_simp;ring
  rw [wishart_spike hG H v ha e,wishart_spike hG H v hq e]
  change wishartCost v G H+(v*log (1+a*g)-a/(1+a*g)*t)/2<wishartCost v G H+(v*log (1+q*g)-q/(1+q*g)*t)/2
  rw [hh' a ha,hh' q hq]
  linarith only [mul_lt_mul_of_pos_left hs hv]

theorem free_gaussian_min (a : η) {v : ℝ} (hv : 0<v) {G H : Matrix ι ι ℝ} (hG : G.PosDef)
    (hH : H.PosDef) {e : ι→ℝ} (he : e≠0) {q : ℝ} (hq : 0≤q) :
    freeRate η v G e H≤wishartCost v (G+spike q e) H ∧
      (freeRate η v G e H=wishartCost v (G+spike q e) H ↔ q=priorVariance v G H e) := by
  rw [free_gaussian_cost a hv hG hH he]
  by_cases hh : q=priorVariance v G H e
  · subst q;exact ⟨le_rfl,iff_of_true rfl rfl⟩
  have hs:=prior_cost_strict hv hG he hq hh
  exact ⟨hs.le,iff_of_false hs.ne hh⟩

omit [Fintype ι] [DecidableEq κ] in
theorem single_column_gram (j : ι) (M : Matrix κ ι ℝ) (h : ∀r k,k≠j→M r k=0) :
    Mᵀ*M=spike (∑r,(M r j)^2) (Pi.single j (1:ℝ)) := by
  ext i k
  by_cases hi : i=j <;> by_cases hk : k=j
  · subst i;subst k;simp [Matrix.mul_apply,spike,vecMulVec_apply,pow_two]
  · subst i;simp [Matrix.mul_apply,spike,vecMulVec_apply,Pi.single_eq_of_ne hk,fun r=>h r k hk]
  · subst k;simp [Matrix.mul_apply,spike,vecMulVec_apply,Pi.single_eq_of_ne hi,fun r=>h r i hi]
  · simp [Matrix.mul_apply,spike,vecMulVec_apply,Pi.single_eq_of_ne hi,fun r=>h r i hi]

theorem one_free_face {G S : Matrix ι ι ℝ} (hG : G.PosDef) (hS : S.PosDef) {v z : ℝ} (hv : 0<v) (j : ι)
    (f : κ→ι) (hf : Function.Injective f) (hmiss : ∀k,f k≠j) (hcover : ∀k,k≠j→∃r,f r=k) :
    jointAccept f G v z S ↔ wishartCost v (G+spike (priorVariance v G S (Pi.single j 1)) (Pi.single j 1)) S≤z := by
  let e : ι→ℝ:=Pi.single j 1
  have he : e≠0:=by intro h;have hi:=congrFun h j;simp [e] at hi
  rw [←free_gaussian_cost j hv hG hS he]
  constructor
  · intro h
    obtain ⟨M,hm,hM⟩:=clean_orbit_of_joint hG f hf h
    let b:=∑r,(M r j)^2
    have hb : 0≤b:=Finset.sum_nonneg fun _ _=>sq_nonneg _
    have heq : Mᵀ*M=spike b e:=single_column_gram j M (fun r k hn=>by obtain ⟨a,rfl⟩:=hcover k hn;exact hm r a)
    rw [heq] at hM
    exact csInf_le ⟨0,fun _ ⟨_,_,u⟩=>accepted_nonneg hv hG u⟩ ⟨b,hb,hM⟩
  · intro h
    let b:=freeLength v G S e
    have hb : 0≤b:=le_max_left ..
    have hr : rankRate ι v G e b S≤z := (free_affine_support j hv hG hS he).1.symm.le.trans h
    apply joint_of_orbit hG f hf _ ((rank_accept j hG hS hv hb e).mpr hr)
    intro k;simp [e,spike,Matrix.vecMulVec_apply,Pi.single_eq_of_ne (hmiss k)]

end
end ConfidenceBalls.Contact
