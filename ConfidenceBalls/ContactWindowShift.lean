module

public import ConfidenceBalls.ContactWindowBudget

/-! Exact transport of the testing exponent between two confidence
levels for the same physical shell and dimension. A bounded additive
change of level preserves both signs of escape in the moving window. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

theorem testing_scale {s v B : ℝ} (hs : 0<s) (hv : 0<v) (hb : 0≤B)
    {G : DiagnosticMatrix} (hG : G.PosDef) (i j : Fin 2) :
    testingExponent (s*v) G i j (s*B)=s*testingExponent v G i j B := by
  let V:=testingCosts v G i j B
  let W:=testingCosts (s*v) G i j (s*B)
  have hc : V.Nonempty:=⟨_,1,Matrix.PosDef.one,rfl⟩
  have hw : W.Nonempty:=⟨_,1,Matrix.PosDef.one,rfl⟩
  have lower {v b : ℝ} (hv : 0<v) (hb : 0≤b) : BddBelow (testingCosts v G i j b):=by
    refine ⟨0,?_⟩;rintro z ⟨H,hH,rfl⟩
    obtain ⟨T,q,hT,_,he⟩:=rank_realized (0:Fin 2) hG hH hv hb (registry i)
    apply le_trans _ (le_max_left ..)
    rw [←he]
    exact add_nonneg (mul_nonneg hv.le (divergence_nonneg hG hT)) (div_nonneg (mul_nonneg hb (Gram.loss_nonneg hG.inv.posSemidef _)) (by norm_num))
  have hn : registry j≠0:=by intro he;have hh:=congrFun he j;simp [registry] at hh
  have map' (z : ℝ) : z∈V ↔ s*z∈W:=by
    constructor
    · rintro ⟨H,hH,rfl⟩
      refine ⟨s•H,hH.smul hs,?_⟩
      rw [rank_scale (0:Fin 2) hG hH hv hb hs,free_scale (0:Fin 2) hG hH hv hs hn,mul_max_of_nonneg _ _ hs.le]
    · rintro ⟨H,hH,he⟩
      let T:=s⁻¹•H
      have hT : T.PosDef:=hH.smul (inv_pos.mpr hs)
      have hd : s•T=H:=by simp [T,smul_smul,hs.ne']
      refine ⟨T,hT,?_⟩
      rw [←hd,rank_scale (0:Fin 2) hG hT hv hb hs,free_scale (0:Fin 2) hG hT hv hs hn,←mul_max_of_nonneg _ _ hs.le] at he
      exact mul_left_cancel₀ hs.ne' he
  change sInf W=s*sInf V
  apply le_antisymm
  · have hh : sInf W/s≤sInf V:=le_csInf hc (fun z hz=>(div_le_iff₀ hs).mpr (by rw [mul_comm];exact csInf_le (lower (mul_pos hs hv) (mul_nonneg hs.le hb)) ((map' _).mp hz)))
    exact (div_le_iff₀ hs).mp hh |>.trans_eq (mul_comm ..)
  · apply le_csInf hw;intro z hz
    have hh : z/s∈V:=(map' _).mpr (by simpa only [mul_div_cancel₀ _ hs.ne'] using hz)
    exact (le_div_iff₀ hs).mp (csInf_le (lower hv hb) hh) |>.trans_eq' (mul_comm ..)

theorem window_shift (d : ℕ) {L J b : ℝ} (hd : 0<(d:ℝ)) (hL : 0<L) (hJ : 0<J) (hb : 0≤b)
    {G : DiagnosticMatrix} (hG : G.PosDef) (i j : Fin 2) :
    windowPosition d J G i j (L/J*b)=windowPosition d L G i j b+(J-L)-log (J/L)/2 := by
  have h:=testing_scale (div_pos hL hJ) (div_pos hd hL) hb hG i j
  rw [show L/J*((d:ℝ)/L)=(d:ℝ)/J by field_simp [hL.ne',hJ.ne']] at h
  rw [windowPosition,windowPosition,h,log_div hJ.ne' hL.ne']
  field_simp [hJ.ne'];ring

end
end ConfidenceBalls.Contact
