module

public import ConfidenceBalls.ContactWindowLowerTilt

/-! Uniform concentration on a fixed neighborhood under a moving central
covariance, by whitening the observations before applying Chebyshev's
inequality to the finitely many entries of their empirical Gram. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology MatrixOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem moving_gram_bound (d : ℕ→ℕ) [∀n,NeZero (d n)] {T : Matrix ι ι ℝ} (hT : T.PosSemidef)
    {t : ℕ→Matrix ι ι ℝ} (ht : Tendsto t atTop (𝓝 T)) (htp : ∀ᶠ n in atTop,(t n).PosSemidef)
    {U : Set (Matrix ι ι ℝ)} (hU : MeasurableSet U) (hneigh : U∈𝓝 T) :
    ∃C:ℝ,0≤C ∧ ∀ᶠ n in atTop,
      (rows (Fin (d n)) (t n)).real (empirical ⁻¹' Uᶜ)≤C/(d n:ℝ) := by
  let I:=(1:Matrix ι ι ℝ)
  let A (n:ℕ):=CFC.sqrt (t n)
  let F:=CFC.sqrt T
  have ht' : Tendsto t atTop (𝓝[{S : Matrix ι ι ℝ | 0≤S}] T) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,htp.mono fun _ h=>h.nonneg⟩
  have ha : Tendsto A atTop (𝓝 F):=by
    open scoped Matrix.Norms.L2Operator in
      exact (CFC.continuousOn_sqrt (A:=Matrix ι ι ℝ) (x:=T) hT.nonneg).tendsto.comp ht'
  have rflF (S : Matrix ι ι ℝ) (hp : S.PosSemidef) : CFC.sqrt S*(CFC.sqrt S)ᵀ=S := by
    rw [(CFC.sqrt_nonneg S).isSelfAdjoint.isHermitian.isSymm.eq,CFC.sqrt_mul_sqrt_self _ hp.nonneg]
  have FFI : F*I*Fᵀ=T:=by rw [show F*I=F from Matrix.mul_one F];exact rflF T hT
  let P:=(atTop:Filter ℕ) ×ˢ 𝓝 I
  have hc : Tendsto (fun z : ℕ×Matrix ι ι ℝ=>A z.1*z.2*(A z.1)ᵀ) P (𝓝 T) := by
    rw [←FFI]
    exact ((ha.comp tendsto_fst).mul tendsto_snd).mul
      ((show Continuous (fun X : Matrix ι ι ℝ=>Xᵀ) by fun_prop).continuousAt.tendsto.comp (ha.comp tendsto_fst))
  obtain ⟨u,hu,b,hb,hboth⟩:=eventually_prod_iff.mp (hc.eventually hneigh)
  let I':ι→ι→ℝ:=I
  change {X:ι→ι→ℝ | b X}∈𝓝 I' at hb
  obtain ⟨ε,hε,he⟩:=Metric.nhds_basis_closedBall.mem_iff.mp hb
  have hin (Y : Matrix ι ι ℝ) (hY : Y∈box I ε) : b Y :=
    he ((dist_pi_le_iff hε.le).mpr fun i=>(dist_pi_le_iff hε.le).mpr (hY i))
  refine ⟨varianceSum I/ε^2,div_nonneg (varianceSum_nonneg _) (sq_nonneg _),?_⟩
  filter_upwards [hu,htp] with n hn hp
  have hm :=color_rows (ρ:=Fin (d n)) (A n)
  rw [show A n*(A n)ᵀ=t n from rflF _ hp] at hm
  let _ : MeasurableSet (empirical (ρ:=Fin (d n)) ⁻¹' Uᶜ):=measurable_empirical hU.compl
  rw [←hm.measureReal_preimage (measurable_empirical hU.compl).nullMeasurableSet]
  have inc : color (A n) ⁻¹' (empirical ⁻¹' Uᶜ)⊆(empirical (ρ:=Fin (d n)) ⁻¹' (box I ε)ᶜ) := by
    intro X hx hh
    exact hx (show empirical (color (A n) X)∈U by rw [empirical_contrast];exact hboth hn (hin _ hh))
  apply (measureReal_mono inc).trans (le_trans (box_failure (ρ:=Fin (d n)) Matrix.PosSemidef.one hε) _)
  rw [Fintype.card_fin];dsimp only [I];apply le_of_eq;ring

theorem strict_full_test (d : ℕ→ℕ) [∀n,NeZero (d n)] (L : ℕ→ℝ) {v : ℝ} (_hv : 0<v)
    (hL : Tendsto L atTop atTop) (hd : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 v))
    {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) (hc : v*divergence G T<1)
    {t : ℕ→Matrix ι ι ℝ} (ht : Tendsto t atTop (𝓝 T)) (hp : ∀ᶠ n in atTop,(t n).PosDef)
    (f : (n : ℕ)→(Fin (d n)→ι→ℝ)→ℝ≥0∞) (hf : ∀n,Measurable (f n)) (hf1 : ∀n X,f n X≤1)
    {k : ℝ} (hsmall : ∀ᶠ n in atTop,(∫⁻X,f n X ∂rows (Fin (d n)) G)≤SingleLower.ee (k-L n)) :
    ∃a C : ℝ, a<1 ∧ 0≤C ∧ ∀ᶠ n in atTop,
      (∫⁻X,f n X ∂rows (Fin (d n)) (t n))≤SingleLower.ee (k-(1-a)*L n)+ENNReal.ofReal (C/(d n:ℝ)) := by
  obtain ⟨a,ha,ha'⟩:=exists_between hc
  let P:=(atTop:Filter ℕ) ×ˢ 𝓝 T
  have hi : Tendsto (fun n=>(t n)⁻¹) atTop (𝓝 T⁻¹):=
    (continuousAt_matrix_inv T (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hT.det_pos.ne')).tendsto.comp ht
  have hlog : Tendsto (fun n=>log (t n).det) atTop (𝓝 (log T.det)):=
    (((show Continuous (fun X : Matrix ι ι ℝ=>X.det) by fun_prop).continuousAt.tendsto.comp ht).log hT.det_pos.ne')
  have hs : Tendsto (fun z : ℕ×Matrix ι ι ℝ=>(d z.1:ℝ)/L z.1*score G (t z.1) z.2) P (𝓝 (v*divergence G T)) := by
    rw [←score_self hT]
    apply (hd.comp tendsto_fst).mul
    unfold score
    have htrace:=((show Continuous (fun X : Matrix ι ι ℝ=>X.trace) by fun_prop).continuousAt (x:=(T⁻¹-G⁻¹)*T)).tendsto.comp
      (((hi.comp (tendsto_fst (f:=atTop) (g:=𝓝 T))).sub (tendsto_const_nhds (f:=P) (x:=G⁻¹))).mul tendsto_snd)
    exact ((tendsto_const_nhds.sub (hlog.comp tendsto_fst)).sub htrace).div_const 2
  obtain ⟨u,hu,b,hb,hboth⟩:=eventually_prod_iff.mp (hs.eventually (gt_mem_nhds ha))
  obtain ⟨U,hsub,hopen,hTU⟩ :=mem_nhds_iff.mp hb
  obtain ⟨C,hC,hout⟩:=moving_gram_bound d hT.posSemidef ht (hp.mono fun _ h=>h.posSemidef) hopen.measurableSet (hopen.mem_nhds hTU)
  refine ⟨a,C,ha',hC,?_⟩
  filter_upwards [hL.eventually_gt_atTop 0,hp,hu,hout,hsmall] with n hLn htn hn h₀ h₁
  let B:=empirical (ρ:=Fin (d n)) ⁻¹' U
  have hB : MeasurableSet B:=measurable_empirical hopen.measurableSet
  have hscore (X : Fin (d n)→ι→ℝ) (hx : X∈B) : (Fintype.card (Fin (d n)):ℝ)*score G (t n) (empirical X)≤a*L n := by
    have hh:=hboth hn (hsub hx)
    change (d n:ℝ)/L n*score G (t n) (empirical X)<a at hh
    rw [Fintype.card_fin]
    apply le_of_lt ((div_lt_iff₀ hLn).mp _)
    simpa only [div_mul_eq_mul_div] using hh
  have good:=restricted_score_test hG htn (f n) (hf n) hB (a*L n) hscore
  have bad : (∫⁻X in Bᶜ,f n X ∂rows (Fin (d n)) (t n))≤ENNReal.ofReal (C/(d n:ℝ)) := by
    apply (lintegral_mono (fun X=>hf1 n X)).trans
    rw [setLIntegral_one,←ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h₀
  rw [←lintegral_add_compl _ hB]
  apply add_le_add _ bad
  apply good.trans ((mul_le_mul_right h₁ _).trans_eq _)
  rw [←SingleLower.ee_add];congr 1;ring

end
end ConfidenceBalls.Contact
