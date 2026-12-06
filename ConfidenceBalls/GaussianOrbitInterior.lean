module

public import ConfidenceBalls.GaussianOrbitBlend

/-! Simultaneous strict witnesses for the unrestricted joint constraint
and the exact nominal orbit at the same diagnostic. Both interpolation
and conversion from confidence units to row units are explicit. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

theorem orbit_interior {G S : Full ι} (hG : G.PosDef) {τ t a : ℝ} (hτ : 0<τ) (ht : 0<t)
    (ht' : t<τ⁻¹) (hta : t<a) (hj : jointAccept (fun _:Unit=>(none : Option ι)) G τ 1 S)
    {T : Matrix ι ι ℝ} (hT : T.PosDef) (Y M : Matrix η ι ℝ) (hgram : Yᵀ*Y+T=diag S)
    (hc : wishartCost τ (diag G) T+factorTrace (diag G) (Y-M) 1/2≤1) :
    ∃ (V : Full ι) (D : Matrix ι ι ℝ) (Y' M' : Matrix (η ⊕ η) ι ℝ),
      strictFace (fun _:Unit=>(none : Option ι)) G a V ∧ D.PosDef ∧
      (Y')ᵀ*Y'+D=diag V ∧ (M')ᵀ*M'=τ⁻¹•(Mᵀ*M) ∧
      divergence (diag G) D+factorTrace (diag G) (Y'-M') 1/2<a ∧
      t*Fiber.value (diag S) (pt S)≤Fiber.value (diag V) (pt V) := by
  let e:=τ⁻¹-t
  have he : 0≤e:=(sub_pos.mpr ht').le
  have htτ : t*τ≤1:=((lt_div_iff₀ hτ).mp (by simpa only [one_div] using ht')).le
  have hD : (diag G).PosDef:=hG.submatrix (Option.some_injective ι)
  have hT' : (blend (diag G) T τ t).PosDef :=
    (hT.smul ht).add_posSemidef (hD.posSemidef.smul (sub_nonneg.mpr htτ))
  let V:=blend G S τ t+e•freeGram M
  refine ⟨V,blend (diag G) T τ t,mixRows t e Y M,mixRows t e M M,?_,hT',?_,?_,?_,?_⟩
  · exact add_free_to_face he M (strict_blend hG _ hτ ht htτ hta hj)
  · rw [mix_gram ht.le he]
    change _=diag (blend G S τ t)+e•diag (freeGram M)
    rw [diag_freeGram,diag_blend,← hgram]
    simp only [blend,smul_add]
    abel
  · rw [mix_gram ht.le he,← add_smul,show t+e=τ⁻¹ by dsimp [e];ring]
  · have hh:=cost_transfer hD hT hτ zero_lt_one ht htτ
    change wishartCost 1 (diag G) (blend (diag G) T τ t)≤t*wishartCost τ (diag G) T at hh
    have hc1 : wishartCost 1 (diag G) (blend (diag G) T τ t)=divergence (diag G) (blend (diag G) T τ t) := by
      simpa only [one_smul,one_mul] using cost_scale (G := diag G) hT' (a := 1) zero_lt_one
    rw [hc1] at hh
    rw [mix_trace ht.le]
    nlinarith [mul_le_mul_of_nonneg_left hc ht.le]
  · have hS : S.PosDef:=by
      obtain ⟨W,hw,hs,_⟩:=hj
      simpa only [add_sub_cancel] using hw.add_posSemidef hs
    exact free_blend_lower hG hS M ht htτ he

end
end ConfidenceBalls.MultiFace
