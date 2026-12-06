module

public import ConfidenceBalls.ContactWindowDesign

/-! A uniform square-root prefactor at the actual dimension ratio,
including nuisance means of arbitrary size. All constants are uniform
as the ratio varies in a neighborhood of a fixed positive value. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

private theorem exact_contact_tails {v L : ℝ} {d : ℕ} (hL : 0<L) (hv : 0<v) (hd : (d:ℝ)=v*L)
    {G : DiagnosticMatrix} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j) {K J : ℝ} (hK : 0<K) (hJ : 0<J)
    (hN : ∀ M : Matrix (Fin d) (Fin 2) ℝ,scoreLaw (nominalTilt v G i j) (nominalMatrix v G i j) M≤ENNReal.ofReal (K/√L)•volume)
    (hF : ∀ M : Matrix (Fin d) (Fin 2) ℝ,scoreLaw (competingTilt v G i j) (nominalMatrix v G i j) M≤ENNReal.ofReal (J/√L)•volume) :
    (∀ u : Fin d→ℝ,L*squaredContact v G i j≤GaussianNorm.normSq u →
      (scoreLaw G (nominalMatrix v G i j) (rankMeans u (registry i))).real (Ioi (L*cutHeight v G i j))≤K/√L*exp (-L)) ∧
    (∀ u : Fin d→ℝ,(scoreLaw G (nominalMatrix v G i j) (rankMeans u (registry j))).real (Iic (L*cutHeight v G i j))≤(J/tiltRatio v G i j)/√L*exp (-L)) := by
  let A:=nominalMatrix v G i j
  obtain ⟨c,hpt,hbias,hsc,hr,_⟩:=design_certificate hG hv i j hij
  obtain ⟨_,hP,hQ⟩:=contact_domain c (0:Fin 2) hv hG (nominal_symmetric hG hv i j hij) hsc
  have hh : c.score c.point=cutHeight v G i j:=by rw [hsc _ c.point_mem,hpt];rfl
  obtain ⟨hn,hf⟩:=tangent_cumulants c (0:Fin 2) hv hG (nominal_symmetric hG hv i j hij) hsc
  let T:=nominalTilt v G i j
  let V:=competingTilt v G i j
  have eq (u : Fin d→ℝ) : L*(GaussianNorm.normSq u/L)=GaussianNorm.normSq u:=mul_div_cancel₀ _ hL.ne'
  constructor
  · intro u hu
    have hu' : c.bias≤GaussianNorm.normSq u/L:=(le_div_iff₀ hL).mpr (by rwa [hbias,mul_comm])
    have hcur:=hn (GaussianNorm.normSq u/L) (div_nonneg (GaussianNorm.normSq_nonneg _) hL.le)
    have hcost : v*centralCoeff G T+(GaussianNorm.normSq u/L)*biasCoeff G T (registry i)≤cutHeight v G i j-1:=
      hcur.trans (by rw [hh];linarith only [mul_nonneg c.slope_pos.le (sub_nonneg.mpr hu')])
    have hψ : cumulant G T (rankMeans u (registry i))-1*(L*cutHeight v G i j)≤ -L:=by
      rw [rank_cumulant,Fintype.card_fin,hd]
      have h:=mul_le_mul_of_nonneg_left hcost hL.le
      rw [mul_add,← mul_assoc,← mul_assoc,eq] at h
      linarith only [h,show L*v=v*L by ring]
    have hm:=gaussian_tilt hG hP (rankMeans u (registry i))
    have cap:=hN (fun r=>tiltedMean G T (rankMeans u (registry i) r))
    have he:=upperTail (scoreLaw G A (rankMeans u (registry i))) (a:=L*cutHeight v G i j) (h:=1) zero_lt_one
      (div_nonneg hK.le (sqrt_nonneg _)) hm.1 (hm.2 ▸ cap)
    rw [div_one] at he
    exact he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hψ) (div_nonneg hK.le (sqrt_nonneg _)))
  · intro u
    rw [hr] at hQ
    have hcur:=hf (GaussianNorm.normSq u/L) (div_nonneg (GaussianNorm.normSq_nonneg _) hL.le)
    rw [hr,hh] at hcur
    have hψ : cumulant G V (rankMeans u (registry j))-(-(tiltRatio v G i j))*(L*cutHeight v G i j)≤ -L:=by
      rw [rank_cumulant,Fintype.card_fin,hd]
      have h:=mul_le_mul_of_nonneg_left hcur hL.le
      rw [mul_add,← mul_assoc,← mul_assoc,eq] at h
      change L*v*centralCoeff G V+GaussianNorm.normSq u*biasCoeff G V (registry j)≤L*(-tiltRatio v G i j*cutHeight v G i j-1) at h
      linarith only [h,show v*L*centralCoeff G V=L*v*centralCoeff G V by ring,
        show -tiltRatio v G i j*(L*cutHeight v G i j)=L*(-tiltRatio v G i j*cutHeight v G i j) by ring]
    rw [neg_mul,sub_neg_eq_add] at hψ
    have hm:=gaussian_tilt hG hQ (rankMeans u (registry j))
    have cap:=hF (fun r=>tiltedMean G V (rankMeans u (registry j) r))
    have he:=lowerTail (scoreLaw G A (rankMeans u (registry j))) (a:=L*cutHeight v G i j) (h:=tiltRatio v G i j)
      (hr ▸ c.ratio_pos) (div_nonneg hJ.le (sqrt_nonneg _)) hm.1 (hm.2 ▸ cap)
    calc
      _≤_:=he
      _≤J/√L*exp (-L)/tiltRatio v G i j:=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hψ) (div_nonneg hJ.le (sqrt_nonneg _))) (hr ▸ c.ratio_pos.le)
      _=(J/tiltRatio v G i j)/√L*exp (-L):=by ring

theorem uniform_contact_tails {G : DiagnosticMatrix} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ) (i j : Fin 2) (hij : i≠j) :
    ∃C>0, ∀ᶠ v in 𝓝 τ, ∀L>0, ∀ d : ℕ,(d:ℝ)=v*L → (τ/8)*L≤((d:ℝ)-2-2)/2 →
    (∀ u : Fin d→ℝ,L*squaredContact v G i j≤GaussianNorm.normSq u →
      (scoreLaw G (nominalMatrix v G i j) (rankMeans u (registry i))).real (Ioi (L*cutHeight v G i j))≤C/√L*exp (-L)) ∧
    (∀ u : Fin d→ℝ,(scoreLaw G (nominalMatrix v G i j) (rankMeans u (registry j))).real (Iic (L*cutHeight v G i j))≤C/√L*exp (-L)) := by
  let A v:=nominalMatrix v G i j
  let r v:=tiltRatio v G i j
  have hp:=tilted_domain hG hτ i j hij
  obtain ⟨htr,ht,hv⟩:=tilts_continuous hG hτ i j hij
  have ca:=(normals_continuous hG hτ i j hij).1
  have hs : ∀ᶠ v in 𝓝 τ,(A v).IsSymm:=(lt_mem_nhds hτ).mono (fun v h=>nominal_symmetric hG h i j hij)
  have hc : 0<τ/8:=by positivity
  obtain ⟨K,hK,hs₁⟩:=locally_uniform_score hp.2.2.1 (nominal_symmetric hG hτ i j hij) hp.1 ht.tendsto ca.tendsto
    ((lt_mem_nhds hτ).mono (fun v h=>(tilted_domain hG h i j hij).2.2.1)) hs hc
  obtain ⟨J,hJ,hs₂⟩:=locally_uniform_score hp.2.2.2 (nominal_symmetric hG hτ i j hij) hp.1 hv.tendsto ca.tendsto
    ((lt_mem_nhds hτ).mono (fun v h=>(tilted_domain hG h i j hij).2.2.2)) hs hc
  let t:=r τ/2
  have ht' : 0<t:=half_pos hp.2.1
  refine ⟨max K (J/t),hK.trans_le (le_max_left ..),?_⟩
  filter_upwards [lt_mem_nhds hτ,hs₁,hs₂,htr.tendsto.eventually (le_mem_nhds (half_lt_self hp.2.1))] with v hv' h₁ h₂ hr
  intro L hL d hd hcut
  obtain ⟨hA,hB⟩:=exact_contact_tails hL hv' hd hG i j hij hK hJ (h₁ d L hL hcut) (h₂ d L hL hcut)
  constructor
  · intro u hu;apply (hA u hu).trans;gcongr;exact le_max_left ..
  · intro u;apply (hB u).trans
    have hr' : J/tiltRatio v G i j≤J/t:=div_le_div_of_nonneg_left hJ.le ht' hr
    gcongr;exact hr'.trans (le_max_right ..)

end
end ConfidenceBalls.Contact
