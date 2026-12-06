module

public import ConfidenceBalls.GaussianOrbitMaximum

/-! Any simultaneous relaxation of the two unit budgets by a factor
1+e costs at most that factor in the radius objective, independently of
the size of the true bias Gram. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem relaxed_configuration {G S : Full ι} (hG : G.PosDef) (hwhite : diag G=1)
    {τ Q : ℝ} (hτ : 0<τ) (hQ : 1≤Q) (hj : jointAccept (anchorOnly ι) G τ Q S)
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (hd : diagnosticAccept τ Q (diag S) B) :
    Fiber.value (diag S) (pt S)≤Q*configurationValue G τ B := by
  let p:=Q⁻¹
  have hQ0 : 0<Q:=zero_lt_one.trans_le hQ
  have hp : 0<p:=inv_pos.mpr hQ0
  have hp1 : p≤1:=inv_le_one_of_one_le₀ hQ
  have hv : p*τ≤τ:=mul_le_of_le_one_left hτ.le hp1
  have hcal : p*Q≤1:=(inv_mul_cancel₀ hQ0.ne').le
  let V:=proxy G τ τ p S
  obtain ⟨hm,hu⟩:=shrink_width hG hwhite hτ hτ hp hp1 hv hcal hj hB hd
  have hpS : S.PosDef:=by obtain ⟨T,ht,hs,_⟩:=hj;simpa only [add_sub_cancel] using ht.add_posSemidef hs
  have hV : V.PosDef:=(hpS.smul hp).add_posSemidef (hG.posSemidef.smul (sub_nonneg.mpr hv))
  have hsD : (diag S).PosDef:=hpS.submatrix (Option.some_injective ι)
  have hvD : (diag V).PosDef:=hV.submatrix (Option.some_injective ι)
  let w:=Fiber.center (diag V) (pt V)
  have low:=Fiber.lower hsD (pt S) w
  rw [fiber_loss hpS.isHermitian.isSymm] at low
  have he:=Fiber.attains hvD (pt V)
  change Fiber.loss (diag V) (pt V) w=Fiber.value (diag V) (pt V) at he
  rw [fiber_loss hV.isHermitian.isSymm] at he
  have hstep : p*Fiber.value (diag S) (pt S)≤Fiber.value (diag V) (pt V) :=
    ((mul_le_mul_of_nonneg_left low hp.le).trans (loss_proxy G S hG.posSemidef hv _)).trans_eq he
  have hc:=compact_configuration_fiber hG hτ (diag V)
  have hh:=le_csSup ((hc.image (Fiber.continuous_value (diag V))).bddAbove) ((mem_image_of_mem (Fiber.value (diag V)) hm))
  have hi:=hstep.trans (hh.trans ((le_max_right ..).trans hu))
  have hz:=mul_le_mul_of_nonneg_left hi hQ0.le
  rwa [← mul_assoc,show Q*p=1 from mul_inv_cancel₀ hQ0.ne',one_mul] at hz

omit [Fintype ι] [DecidableEq ι] in
theorem anchor_penalty (G V : Full ι) :
    ((G.submatrix (anchorOnly ι) (anchorOnly ι))⁻¹*V.submatrix (anchorOnly ι) (anchorOnly ι)).trace=
      (G none none)⁻¹*V none none := by
  change ((MultiGaussian.scalar (G none none))⁻¹*MultiGaussian.scalar (V none none)).trace=_
  simp [MultiGaussian.scalar,Matrix.trace,Matrix.mul_apply,Ring.inverse_eq_inv]

theorem central_bound_general {G T : Matrix ι ι ℝ} (hG : G.PosDef) (ht : T.PosDef) {τ : ℝ} (hτ : 0<τ)
    (hc : wishartCost τ G T≤1) (j : ι) : T j j≤Radial.upperRadius τ 0 1*G j j := by
  let f : Unit→ι:=fun _=>j
  have hj : jointAccept id G τ 1 T:=
    ⟨T,ht,by rw [sub_self];exact Matrix.PosSemidef.zero,by simpa using hc⟩
  have h:=reliable_marginal hG id Function.injective_id f (fun _ _ _=>Subsingleton.elim ..) hτ hj
  exact scalar_le_cut hτ (hG.diag_pos (i := j)) (root_safe hτ (hG.diag_pos (i := j))) h

end
end ConfidenceBalls.MultiFace
