module

public import ConfidenceBalls.ContactGaussianErrors

/-! Exact Fenchel contact identities for the actual Gaussian cumulants. The
reverse inequality uses the Gaussian covariance divergence and a completed
square at each mean factor. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

omit [DecidableEq η] in
theorem factor_bias_sum {G T : Matrix ι ι ℝ} (M : Matrix η ι ℝ) (e : ι→ℝ) (b : ℝ)
    (hM : Mᵀ*M=spike b e) :
    (∑r,biasCoeff G T (M r))=b*biasCoeff G T e := by
  let D:=T*G⁻¹
  have hh (A : Matrix ι ι ℝ) : ∑r,Gram.loss A (M r)=b*Gram.loss A e := by
    rw [← trace_scatter A M,scatter_matrix M]
    change (A*(Mᵀ*M)).trace=_
    rw [hM,spike,Matrix.mul_smul,trace_smul,smul_eq_mul,mul_vecMulVec,trace_vecMulVec,dotProduct_comm];rfl
  have he (m : ι→ℝ) : Gram.loss T⁻¹ (tiltedMean G T m)=Gram.loss (Dᵀ*T⁻¹*D) m := by
    dsimp [tiltedMean,D];rw [mulVec_mulVec,loss_factor]
  simp only [biasCoeff,he,← Finset.sum_div,Finset.sum_sub_distrib,hh]
  ring

omit [DecidableEq η] in
theorem cumulant_le_on_factor {G A : Matrix ι ι ℝ} {s : ℝ} (hG : G.PosDef)
    (hP : (G⁻¹-(2*s) • A).PosDef) {τ b z : ℝ} (hτ : 0<τ) (e : ι→ℝ) {H : Matrix ι ι ℝ}
    (hz : orbitAccept η G τ z H (spike b e)) :
    let T:=tiltedCov G A s
    s*(A*H).trace-(τ*centralCoeff G T+b*biasCoeff G T e)≤z := by
  obtain ⟨S,Y,M,hS,hH,hM,hw⟩:=hz
  let T:=tiltedCov G A s
  have hT : T.PosDef := hP.inv
  have hTi : T⁻¹=G⁻¹-(2*s) • A := Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne')
  let R:=τ⁻¹ • S
  have hR : R.PosDef:=hS.smul (inv_pos.mpr hτ)
  have he : τ • R=S := by simp [R,smul_smul,hτ.ne']
  have hc : s*(A*S).trace-τ*centralCoeff G T≤wishartCost τ G S := by
    have hh:=score_le_rate (G := G) hT hR
    rw [score,hTi,show G⁻¹-(2*s) • A-G⁻¹=-(2*s) • A by module,Matrix.smul_mul,trace_smul,smul_eq_mul] at hh
    rw [← he,cost_scale hR hτ,Matrix.mul_smul,trace_smul,smul_eq_mul,centralCoeff]
    nlinarith only [mul_le_mul_of_nonneg_left hh hτ.le]
  have hv (r : η) : s*Gram.loss A (Y r)-biasCoeff G T (M r)≤Gram.loss G⁻¹ ((Y-M) r)/2 := by
    have hh:=score_decomposition hG hP (M r) (Y r)
    change shiftedScore G T (M r) (tiltedMean G T (M r)) (Y r)=s*Gram.loss A (Y r)-rowCumulant G T (M r) at hh
    rw [shiftedScore,rowCumulant] at hh
    change _≤Gram.loss G⁻¹ (Y r-M r)/2
    rw [biasCoeff]
    linarith only [hh,Gram.loss_nonneg hT.inv.posSemidef (Y r-tiltedMean G T (M r))]
  have hs:=Finset.sum_le_sum (s := Finset.univ) (fun (r:η) _=>hv r)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,factor_bias_sum M e b hM,← Finset.sum_div] at hs
  have hy : (A*(Yᵀ*Y)).trace=∑r,Gram.loss A (Y r) := by
    have hh:=trace_scatter A Y
    rw [scatter_matrix Y] at hh
    exact hh
  rw [← hH,Matrix.mul_add,trace_add,hy]
  change s*((∑r,Gram.loss A (Y r))+(A*S).trace)-(τ*centralCoeff G T+b*biasCoeff G T e)≤_
  linarith

theorem admissible_factor (a : η) {G H : Matrix ι ι ℝ} {τ b : ℝ} (hH : H.PosDef)
    (hb : 0≤b) (e : ι→ℝ) : ∃ z, orbitAccept η G τ z H (spike b e) := by
  let M:=factorAt a b e
  let Y : Matrix η ι ℝ:=0
  exact ⟨_,H,Y,M,hH,by simp [Y],factorAt_gram a hb e,le_rfl⟩

theorem cumulant_support_lower (a : η) {G A : Matrix ι ι ℝ} {s : ℝ} (hG : G.PosDef)
    (hP : (G⁻¹-(2*s) • A).PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (e : ι→ℝ)
    {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    let T:=tiltedCov G A s
    s*(A*H).trace-(τ*centralCoeff G T+b*biasCoeff G T e)≤rankRate η τ G e b H := by
  change _≤sInf {z : ℝ | orbitAccept η G τ z H (spike b e)}
  apply le_csInf (show {z : ℝ | orbitAccept η G τ z H (spike b e)}.Nonempty from admissible_factor a hH hb e)
  intro z hz
  exact cumulant_le_on_factor hG hP hτ e hz

/-- At the nominal contact the positive tilt attains the level one exactly.
The opposing tilt attains the same level after conjugating all competing
lengths, without assuming that a finite competing optimum is selected. -/
theorem tangent_equalities {G A : Matrix ι ι ℝ} {e f : ι→ℝ} {τ : ℝ}
    (c : SupportingContact {H : Matrix ι ι ℝ | H.PosDef}
      (fun p=>rankRate η τ G e p.2 p.1) (freeRate η τ G f))
    (a : η) (hτ : 0<τ) (hG : G.PosDef) (hA : A.IsSymm)
    (hsc : ∀ H : Matrix ι ι ℝ, H.PosDef→c.score H=(A*H).trace) :
    let T:=tiltedCov G A 1
    let V:=tiltedCov G A (-c.ratio)
    c.score c.point-(τ*centralCoeff G T+c.bias*biasCoeff G T e)=1 ∧
    -c.ratio*c.score c.point-sSup ((fun b=>τ*centralCoeff G V+b*biasCoeff G V f) '' Ici 0)=1 := by
  let T:=tiltedCov G A 1
  let V:=tiltedCov G A (-c.ratio)
  let Z (b : ℝ):=τ*centralCoeff G V+b*biasCoeff G V f
  obtain ⟨_,hP,hQ⟩:=contact_domain c a hτ hG hA hsc
  obtain ⟨hs,hc⟩:=tangent_cumulants c a hτ hG hA hsc
  have he:=cumulant_support_lower a hG hP hτ c.bias_pos.le e c.point_mem
  change _≤rankRate η τ G e c.bias c.point at he
  rw [show rankRate η τ G e c.bias c.point=1 from c.nominal_eq,← hsc _ c.point_mem] at he
  have hupper (z) (hz : z∈Z '' Ici 0) : z≤ -c.ratio*c.score c.point-1 := by
    obtain ⟨b,hb,rfl⟩:=hz
    exact hc b hb
  have hbdd : BddAbove (Z '' Ici 0) := ⟨_,hupper⟩
  have hup := csSup_le ((nonempty_Ici (a := (0:ℝ))).image Z) hupper
  have hlo : -c.ratio*c.score c.point-sSup (Z '' Ici 0)≤freeRate η τ G f c.point := by
    apply le_csInf
    · obtain ⟨z,hz⟩:=admissible_factor (G := G) (τ := τ) a c.point_mem (b := 0) le_rfl f
      exact ⟨z,0,le_rfl,hz⟩
    · rintro z ⟨b,hb,hz⟩
      have hh:=cumulant_le_on_factor hG hQ hτ f hz
      change -c.ratio*(A*c.point).trace-Z b≤z at hh
      rw [← hsc _ c.point_mem] at hh
      linarith only [hh,le_csSup hbdd (mem_image_of_mem Z hb)]
  rw [show freeRate η τ G f c.point=1 from c.competing_eq] at hlo
  constructor
  · have hh:=hs c.bias c.bias_pos.le
    linarith
  · change -c.ratio*c.score c.point-sSup (Z '' Ici 0)=1
    linarith

end
end ConfidenceBalls.Contact
