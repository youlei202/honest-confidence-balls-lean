module

public import ConfidenceBalls.ContactWindowMoving

/-! A bounded deficit in the nominal noncentrality changes only the
multiplicative constant in the moving-design two-sided voting bound. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

private theorem nominal_slack {v L E : ℝ} {d : ℕ} (hL : 0<L) (hv : 0<v) (hd : (d:ℝ)=v*L)
    {G : DiagnosticMatrix} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j) {K : ℝ} (hK : 0<K)
    (hN : ∀ M : Matrix (Fin d) (Fin 2) ℝ,scoreLaw (nominalTilt v G i j) (nominalMatrix v G i j) M≤ENNReal.ofReal (K/√L)•volume)
    (u : Fin d→ℝ) (hu : L*squaredContact v G i j-E≤GaussianNorm.normSq u) :
    (scoreLaw G (nominalMatrix v G i j) (rankMeans u (registry i))).real (Ioi (L*cutHeight v G i j))≤
      (K*exp (-biasCoeff G (nominalTilt v G i j) (registry i)*E))/√L*exp (-L) := by
  let A:=nominalMatrix v G i j
  let T:=nominalTilt v G i j
  obtain ⟨c,hpt,hbias,hsc,_,hsl⟩:=design_certificate hG hv i j hij
  obtain ⟨_,hP,_⟩:=contact_domain c (0:Fin 2) hv hG (nominal_symmetric hG hv i j hij) hsc
  have hh : c.score c.point=cutHeight v G i j:=by rw [hsc _ c.point_mem,hpt];rfl
  obtain ⟨hn,_⟩:=tangent_cumulants c (0:Fin 2) hv hG (nominal_symmetric hG hv i j hij) hsc
  let b:=GaussianNorm.normSq u/L
  have heq : L*b=GaussianNorm.normSq u:=mul_div_cancel₀ _ hL.ne'
  have hu' : L*c.bias-GaussianNorm.normSq u≤E:=by rw [hbias];linarith
  have hs:=mul_le_mul_of_nonneg_left (hn b (div_nonneg (GaussianNorm.normSq_nonneg _) hL.le)) hL.le
  change L*(v*centralCoeff G T+b*biasCoeff G T (registry i))≤L*(c.score c.point-1-c.slope*(b-c.bias)) at hs
  have hψ : cumulant G T (rankMeans u (registry i))-1*(L*cutHeight v G i j)≤ -L+c.slope*E:=by
    rw [rank_cumulant,Fintype.card_fin,hd,←hh]
    nlinarith only [hs,mul_le_mul_of_nonneg_left hu' c.slope_pos.le,
      congrArg (fun z=>z*biasCoeff G T (registry i)) heq,congrArg (fun z=>z*c.slope) heq]
  have hm:=gaussian_tilt hG hP (rankMeans u (registry i))
  have cap:=hN (fun r=>tiltedMean G T (rankMeans u (registry i) r))
  have hz:=upperTail (scoreLaw G A (rankMeans u (registry i))) (a:=L*cutHeight v G i j) (h:=1) zero_lt_one
    (div_nonneg hK.le (sqrt_nonneg _)) hm.1 (hm.2 ▸ cap)
  rw [div_one] at hz
  apply hz.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr hψ) (div_nonneg hK.le (sqrt_nonneg _))).trans_eq _)
  rw [hsl,exp_add];unfold nominalTilt;ring

private theorem coeff_tendsto {α : Type*} {l : Filter α} {G T : DiagnosticMatrix} (hG : G.PosDef) (hT : T.PosDef)
    (e : Fin 2→ℝ) {D W : α→DiagnosticMatrix} (hd : Tendsto D l (𝓝 G)) (hw : Tendsto W l (𝓝 T)) :
    Tendsto (fun n=>biasCoeff (D n) (W n) e) l (𝓝 (biasCoeff G T e)) := by
  have invc {A : DiagnosticMatrix} (hA : A.PosDef) {f : α→DiagnosticMatrix} (hf : Tendsto f l (𝓝 A)) :
      Tendsto (fun n=>(f n)⁻¹) l (𝓝 A⁻¹):=(continuousAt_matrix_inv A (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hA.det_pos.ne')).tendsto.comp hf
  have mv : Continuous (fun z : DiagnosticMatrix×(Fin 2→ℝ)=>z.1*ᵥz.2):=by unfold Matrix.mulVec dotProduct;fun_prop
  have ml : Continuous (fun z : DiagnosticMatrix×(Fin 2→ℝ)=>Gram.loss z.1 z.2):=by unfold Gram.loss Matrix.mulVec dotProduct;fun_prop
  have gi:=invc hG hd
  have vi:=invc hT hw
  have p:=mv.continuousAt.tendsto.comp (gi.prodMk_nhds (tendsto_const_nhds (x:=e)))
  have q:=mv.continuousAt.tendsto.comp (hw.prodMk_nhds p)
  unfold biasCoeff tiltedMean
  exact ((ml.continuousAt.tendsto.comp (vi.prodMk_nhds q)).sub (ml.continuousAt.tendsto.comp (gi.prodMk_nhds (tendsto_const_nhds (x:=e))))).div_const 2

theorem moving_contact_tails_slack {α : Type*} {l : Filter α} {v : α→ℝ} {D : α→DiagnosticMatrix} {τ : ℝ} {G : DiagnosticMatrix}
    (hG : G.PosDef) (hτ : 0<τ) (i j : Fin 2) (hij : i≠j)
    (vs : Tendsto v l (𝓝 τ)) (Gs : Tendsto D l (𝓝 G)) (hDs : ∀ᶠ n in l,(D n).PosDef) {E : ℝ} (hE : 0≤E) :
    ∃C>0, ∀ᶠ n in l, ∀L>0, ∀d:ℕ, (d:ℝ)=v n*L → (τ/8)*L≤((d:ℝ)-2-2)/2 →
    (∀u:Fin d→ℝ, L*squaredContact (v n) (D n) i j-E≤GaussianNorm.normSq u →
      (scoreLaw (D n) (nominalMatrix (v n) (D n) i j) (rankMeans u (registry i))).real (Ioi (L*cutHeight (v n) (D n) i j))≤C/√L*exp (-L)) ∧
    (∀u:Fin d→ℝ,(scoreLaw (D n) (nominalMatrix (v n) (D n) i j) (rankMeans u (registry j))).real (Iic (L*cutHeight (v n) (D n) i j))≤C/√L*exp (-L)) := by
  have hp:=tilted_domain hG hτ i j hij
  have ht:=(moving_tilts hG hτ i j hij vs Gs hDs).2.1
  have ca:=(moving_normals hG hτ i j hij vs Gs hDs).1
  have cs:=(coeff_tendsto hG hp.2.2.1 (registry i) Gs ht).neg
  let M:=-biasCoeff G (nominalTilt τ G i j) (registry i)+1
  have hpos:=vs.eventually (lt_mem_nhds hτ)
  have hs : ∀ᶠ n in l,(nominalMatrix (v n) (D n) i j).IsSymm:=(hDs.and hpos).mono (fun n h=>nominal_symmetric h.1 h.2 i j hij)
  obtain ⟨K,hK,hs₁⟩:=locally_uniform_score hp.2.2.1 (nominal_symmetric hG hτ i j hij) hp.1 ht ca
    ((hDs.and hpos).mono (fun n h=>(tilted_domain h.1 h.2 i j hij).2.2.1)) hs (by positivity : 0<τ/8)
  obtain ⟨J,hJ,hj⟩:=moving_contact_tails hG hτ i j hij vs Gs hDs
  refine ⟨max (K*exp (M*E)) J,hJ.trans_le (le_max_right ..),?_⟩
  filter_upwards [hDs,hpos,hs₁,hj,cs.eventually (ge_mem_nhds (lt_add_one _))] with n hn hv hK1 hJ1 hM
  intro L hL d hd hcut;constructor
  · intro u hu
    apply (nominal_slack hL hv hd hn i j hij hK (hK1 d L hL hcut) u hu).trans
    have hu : K*exp (-biasCoeff (D n) (nominalTilt (v n) (D n) i j) (registry i)*E)≤K*exp (M*E):=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hM hE)) hK.le
    gcongr;exact hu.trans (le_max_left ..)
  · intro u;apply ((hJ1 _ hL d hd hcut).2 u).trans;gcongr;exact le_max_right ..

end
end ConfidenceBalls.Contact
