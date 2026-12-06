module

public import ConfidenceBalls.ContactWindowLowerNormal
public import ConfidenceBalls.ContactWindowLowerErrors

/-! Continuity and identifiability of the conditional Gaussian factors of
a full covariance at the moving contact. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian MultiFace TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem regression_parameters_eq {R S : Matrix Unit Unit ℝ} {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {w z : ι→ℝ} (he : regressionCov R H (regressionWeight w)=regressionCov S H (regressionWeight z)) :
    R=S ∧ w=z := by
  have hh:=congrArg Matrix.toBlocks₁₂ he
  change regressionWeight w*H=regressionWeight z*H at hh
  have h':=congrArg (fun U : Matrix Unit ι ℝ=>U*H⁻¹) hh
  simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),Matrix.mul_one] at h'
  have hw : w=z:=congrFun h' ()
  subst z
  have h0:=congrArg Matrix.toBlocks₁₁ he
  change R+_=S+_ at h0
  exact ⟨add_right_cancel h0,rfl⟩

theorem matched_parameters {F V : Full ι} (hV : V.PosDef) {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (hd : MultiFace.diag V=H) (he : pullStudy V=extendedRegistry F H) :
    conditionalResidual V=conditionalResidual F ∧ conditionalWeights V=conditionalWeights F := by
  rw [←regression_original hV,hd] at he
  exact regression_parameters_eq hH he

theorem conditional_factors_continuous {F : Full ι} (hF : F.PosDef) :
    ContinuousAt conditionalResidual F ∧ ContinuousAt conditionalWeights F := by
  let D:=MultiFace.diag F
  have hp : D.PosDef:=hF.submatrix (Option.some_injective _)
  have hc : Continuous (MultiFace.diag (ι:=ι)):=by unfold MultiFace.diag;fun_prop
  have hi := (continuousAt_matrix_inv D (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hp.det_pos.ne')).comp (hc.continuousAt (x:=F))
  have cp : Continuous (pt (ι:=ι)):=by unfold pt;fun_prop
  have vec : Continuous (fun x : Matrix ι ι ℝ×(ι→ℝ)=>x.1*ᵥx.2):=by unfold Matrix.mulVec dotProduct;fun_prop
  have weig : ContinuousAt (conditionalWeights (ι:=ι)) F:=vec.continuousAt.comp (hi.prodMk (continuous_snd.comp cp).continuousAt)
  have energy : Continuous (fun x : Matrix ι ι ℝ×(ι→ℝ)=>Gram.loss x.1 x.2):=by unfold Gram.loss Matrix.mulVec dotProduct;fun_prop
  have val := (continuous_fst.comp cp).continuousAt.sub (energy.continuousAt.comp (hi.prodMk (continuous_snd.comp cp).continuousAt))
  exact ⟨(show Continuous residualBlock by unfold residualBlock;fun_prop).continuousAt.comp val,weig⟩

theorem window_factors_tendsto {α : Type*} {l : Filter α} {v r : α→ℝ} {D : DiagnosticMatrix}
    (hD : D.PosDef) (i j : Fin 2) (hij : i≠j) (hv : Tendsto v l (𝓝 1)) (hr : Tendsto r l (𝓝 1)) :
    Tendsto (fun n=>windowCov (v n) (r n) D i j) l (𝓝 (point 1 D i j)) ∧
    Tendsto (fun n=>windowPrior (v n) (r n) D i j) l (𝓝 (priorVariance 1 D (point 1 D i j) (registry j))) ∧
    Tendsto (fun n=>tiltRatio (v n/r n) D i j) l (𝓝 (tiltRatio 1 D i j)) := by
  have hs : Tendsto (fun n=>v n/r n) l (𝓝 1):=by change Tendsto (v/r) l (𝓝 1);simpa only [div_one] using hv.div hr one_ne_zero
  have hp:=(point_continuous hD zero_lt_one i j hij).tendsto.comp hs
  have he : registry j≠0:=by intro he;have h:=congrFun he j;simp [registry] at h
  have hb:=(freeLength_continuous hD he).tendsto.comp (hs.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hp))
  have hT:=(hv.inv₀ one_ne_zero).smul (hr.smul hp)
  simp only [inv_one,one_smul] at hT
  exact ⟨hT,hb.div hs one_ne_zero,(tilts_continuous hD zero_lt_one i j hij).1.tendsto.comp hs⟩

theorem moving_residual_tail (d : ℕ→ℕ) [∀n,NeZero (d n)] (hd : Tendsto (fun n=>(d n:ℝ)) atTop atTop)
    {V : Matrix Unit Unit ℝ} (hV : V.PosSemidef) {t : ℕ→Matrix Unit Unit ℝ} (ht : Tendsto t atTop (𝓝 V))
    (hpos : ∀ᶠ n in atTop,(t n).PosSemidef) {a : ℝ} (ha : a<V () ()) :
    Tendsto (fun n=>(residualLaw (Fin (d n)) (t n)) {g | ‖g‖^2<(d n:ℝ)*a}) atTop (𝓝 0) := by
  let U:= {H : Matrix Unit Unit ℝ | a<H () ()}
  have cu : Continuous (fun H : Matrix Unit Unit ℝ=>H () ()):=by fun_prop
  have hu : U∈𝓝 V:=cu.continuousAt (lt_mem_nhds ha)
  obtain ⟨C,_,hb⟩:=moving_gram_bound d hV ht hpos (measurableSet_lt measurable_const cu.measurable) hu
  have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=C)).div_atTop hd)
  simp only [Function.comp_def,ENNReal.ofReal_zero] at hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc (Eventually.of_forall fun _=>bot_le)
  filter_upwards [hb] with n hn
  rw [residualLaw,Measure.map_apply measurable_residualData (measurableSet_lt (by fun_prop) measurable_const)]
  apply (measure_mono (t:=empirical (ρ:=Fin (d n)) ⁻¹' Uᶜ) _).trans
  · rw [←ofReal_measureReal];exact ENNReal.ofReal_le_ofReal hn
  · intro X hx hx'
    change ‖residualData X‖^2<(d n:ℝ)*a at hx
    change a<empirical X () () at hx'
    rw [residual_energy,Fintype.card_fin] at hx
    exact hx.not_ge (mul_le_mul_of_nonneg_left hx'.le (Nat.cast_nonneg _))

end
end ConfidenceBalls.Contact
