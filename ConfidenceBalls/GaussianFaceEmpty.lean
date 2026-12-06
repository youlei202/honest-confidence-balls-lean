module

public import ConfidenceBalls.GaussianFaceRules

/-! With only the anchor retained, the matrix program reduces exactly
to the upper central chi-square radius of the trusted study. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem root_safe {τ g : ℝ} (hτ : 0<τ) (hg : 0<g) :
    safeCut τ g (Radial.upperRadius τ 0 1*g) := by
  let v:=Radial.upperParam τ 0 1
  have hv:=Radial.upper_spec hτ (k := 0) le_rfl (u := 1) zero_lt_one
  change 1<v ∧ Radial.energy τ 0 v=2*1 at hv
  have he : Radial.upperRadius τ 0 1=τ*v := by simp [Radial.upperRadius,Radial.radiusAt,v]
  rw [he]
  apply safe_of_chi_cost hτ hg (by nlinarith [mul_pos (mul_pos hτ hg) (sub_pos.mpr hv.1)])
  rw [mul_div_cancel_right₀ _ hg.ne',show τ*v*g/(τ*g)=v by field_simp]
  have h:=hv.2
  simp only [Radial.energy,zero_mul,add_zero] at h
  linarith

theorem anchor_cap {G : Full ι} (hG : G.PosDef) {A : Finset ι} {τ : ℝ} (hτ : 0<τ)
    {S : Full ι} (hs : jointAccept (incl A) G τ 1 S) : S none none≤Radial.upperRadius τ 0 1*G none none := by
  let f : Unit→Option A:=fun _=>none
  have hh:=reliable_marginal hG (incl A) (incl_injective A) f (fun _ _ _=>Subsingleton.elim ..) hτ hs
  exact scalar_le_cut hτ (hG.diag_pos (i := none)) (root_safe hτ (hG.diag_pos (i := none))) hh

private theorem empty_objective [IsEmpty ι] (H : Matrix ι ι ℝ) (P : Fiber.Point ι) :
    Fiber.value H P=P.1 := by simp [Fiber.value,Gram.loss,dotProduct]

theorem empty_contribution [IsEmpty ι] {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (hF : F.Nonempty)
    {τ cut : ℝ} (hτ : 0<τ) (J : Finset ι) :
    IsGreatest {z : ℝ | ∃H : Matrix ι ι ℝ, (∀i,H i i≤cut) ∧ jointAccept (Subtype.val : J→ι) (diag G) τ 1 H ∧
      z∈Fiber.value H '' convexHull ℝ (unionFiber G F τ H)} (Radial.upperRadius τ 0 1*G none none) := by
  classical
  let v:=Radial.upperParam τ 0 1
  let q:=Radial.upperRadius τ 0 1
  have hv:=Radial.upper_spec hτ (k := 0) le_rfl (u := 1) zero_lt_one
  have he : q=τ*v := by simp [q,v,Radial.upperRadius,Radial.radiusAt]
  have hv0 : 0<v := zero_lt_one.trans hv.1
  have hq : 0<q := he ▸ mul_pos hτ hv0
  let S:=q•G
  let H:=diag S
  have hcard : Fintype.card (Option ι)=1 := by simp
  have hW : wishartCost τ G S=1 := by
    have hS : S=τ•(v•G) := by dsimp [S];rw [he,smul_smul]
    rw [hS,cost_scale (hG.smul hv0) hτ]
    simp only [divergence,Matrix.mul_smul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
      Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,hcard,Nat.cast_one,Matrix.det_smul,pow_one,
      log_mul hv0.ne' hG.det_pos.ne']
    have hv':=hv.2
    change Radial.energy τ 0 v=2*1 at hv'
    simp only [Radial.energy,zero_mul,add_zero] at hv'
    linarith
  obtain ⟨A,hA⟩:=hF
  have hj : jointAccept (incl A) G τ 1 S := by
    refine ⟨S,hG.smul hq,by rw [sub_self];exact Matrix.PosSemidef.zero,?_⟩
    simp [hW]
  have hD : jointAccept (Subtype.val : J→ι) (diag G) τ 1 H := by
    have hp : H.PosDef := (hG.smul hq).submatrix (Option.some_injective ι)
    refine ⟨H,hp,by rw [sub_self];exact Matrix.PosSemidef.zero,?_⟩
    simp [wishartCost]
  constructor
  · have hpt : pt S∈unionFiber G F τ H := ⟨A,hA,S,hj,rfl,rfl⟩
    refine ⟨H,fun i=>isEmptyElim i,hD,pt S,subset_convexHull ℝ _ hpt,?_⟩
    rw [empty_objective]
    rfl
  · rintro z ⟨H',_,_,P,hP,rfl⟩
    have hb (P' : Fiber.Point ι) (h : P'∈unionFiber G F τ H') : Fiber.loss H' P' 0 ≤ q*G none none := by
      obtain ⟨A,hA,S',hs,_,rfl⟩:=h
      simpa only [Fiber.loss,pt,dotProduct_zero,mul_zero,Gram.loss,Matrix.mulVec_zero,add_zero] using
        anchor_cap hG hτ hs
    have hh:=Fiber.extend_to_hull H' hb P hP
    simpa [empty_objective,Fiber.loss,Gram.loss] using hh

end
end ConfidenceBalls.MultiFace
