module

public import ConfidenceBalls.ContactGaussianDomain

/-! A rank-one nominal diagnostic and the competing face at all lengths have
strictly smaller error than the confidence budget at Gaussian tangency.
Bounded changes in the dimension and the nominal squared length are included. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]
variable {G A : Matrix ι ι ℝ} {e f : ι→ℝ} {τ : ℝ}
    (c : SupportingContact {H : Matrix ι ι ℝ | H.PosDef}
      (fun p=>rankRate η τ G e p.2 p.1) (freeRate η τ G f))

/-- The factor cost gives both supporting cumulant inequalities with the
unrestricted competing bias. There is no probabilistic hypothesis. -/
theorem tangent_cumulants (a : η) (hτ : 0<τ) (hG : G.PosDef) (hA : A.IsSymm)
    (hsc : ∀ H : Matrix ι ι ℝ, H.PosDef→c.score H=(A*H).trace) :
    let T:=tiltedCov G A 1
    let V:=tiltedCov G A (-c.ratio)
    (∀ b≥0,τ*centralCoeff G T+b*biasCoeff G T e≤c.score c.point-1-c.slope*(b-c.bias)) ∧
    (∀ b≥0,τ*centralCoeff G V+b*biasCoeff G V f≤ -c.ratio*c.score c.point-1) := by
  obtain ⟨_,hP,hQ⟩:=contact_domain c a hτ hG hA hsc
  constructor
  · intro b hb
    let T:=tiltedCov G A 1
    let q:=tiltedMean G T e
    let H:=tiltedDiagnostic τ b T q
    have hh : H.PosDef := tiltedDiagnostic_posDef hτ hb hP.inv _
    have hi:= (c.nominal_support H hh b hb).trans (tiltedDiagnostic_cost a hτ hb hG hP.inv e q).1
    rw [hsc H hh] at hi
    change _≤τ*divergence G T+b*Gram.loss G⁻¹ (q-e)/2 at hi
    have hk:=attained_cumulant hG hP τ b e
    change 1*(A*H).trace-(τ*divergence G T+b*Gram.loss G⁻¹ (q-e)/2)=_ at hk
    linarith
  · intro b hb
    let V:=tiltedCov G A (-c.ratio)
    let q:=tiltedMean G V f
    let H:=tiltedDiagnostic τ b V q
    have hh : H.PosDef := tiltedDiagnostic_posDef hτ hb hQ.inv _
    have hi:= (c.competing_support H hh).trans (tiltedDiagnostic_cost a hτ hb hG hQ.inv f q).2
    rw [hsc H hh] at hi
    change _≤τ*divergence G V+b*Gram.loss G⁻¹ (q-f)/2 at hi
    have hk:=attained_cumulant hG hQ τ b f
    change (-c.ratio)*(A*H).trace-(τ*divergence G V+b*Gram.loss G⁻¹ (q-f)/2)=_ at hk
    linarith

/-- Fixed full confidence level with a uniform square-root prefactor.
The same hyperplane works for every competing length and for every nominal
length above the contact or within a bounded raw squared distance below it. -/
theorem gaussian_contact_errors (a : η) (hτ : 0<τ) (hG : G.PosDef) (hA : A.IsSymm)
    (hsc : ∀ H : Matrix ι ι ℝ, H.PosDef→c.score H=(A*H).trace) (D E : ℝ) :
    ∃ C>0, ∃ L₀>0, ∀ L≥L₀, ∀ d : ℕ, |(d:ℝ)-τ*L|≤D →
    (∀ u : Fin d→ℝ, L*c.bias-GaussianNorm.normSq u≤E →
      (scoreLaw G A (rankMeans u e)).real (Ioi (L*c.score c.point))≤C/√L*exp (-L)) ∧
    (∀ u : Fin d→ℝ, (scoreLaw G A (rankMeans u f)).real (Iic (L*c.score c.point))≤C/√L*exp (-L)) := by
  obtain ⟨hne,hP,hQ⟩:=contact_domain c a hτ hG hA hsc
  let T:=tiltedCov G A 1
  let V:=tiltedCov G A (-c.ratio)
  have hc : 0<τ/4 := by positivity
  obtain ⟨K,hK,capK⟩:=uniform_score_domination (show T.PosDef from hP.inv) hA hne hc
  obtain ⟨J,hJ,capJ⟩:=uniform_score_domination (show V.PosDef from hQ.inv) hA hne hc
  let dN:=D*|centralCoeff G T|+c.slope*E
  let dC:=D*|centralCoeff G V|
  let N:=K*exp dN
  let W:=(J/c.ratio)*exp dC
  let L₀:=2*(|D|+(Fintype.card ι:ℝ)+2)/τ
  refine ⟨max N W,lt_of_lt_of_le (mul_pos hK (exp_pos _)) (le_max_left _ _),L₀,by dsimp [L₀];positivity,?_⟩
  intro L hL₀ d hd
  have hL : 0<L := lt_of_lt_of_le (by dsimp [L₀];positivity) hL₀
  have hcut : (τ/4)*L≤((d:ℝ)-(Fintype.card ι:ℝ)-2)/2 := by
    have hb:=(div_le_iff₀ hτ).mp hL₀
    linarith [(abs_le.mp hd).1,le_abs_self D]
  have pert (R : Matrix ι ι ℝ) : ((d:ℝ)-τ*L)*centralCoeff G R≤D*|centralCoeff G R| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hd (abs_nonneg _)))
  obtain ⟨nom,comp⟩:=tangent_cumulants c a hτ hG hA hsc
  let B (u : Fin d→ℝ):=GaussianNorm.normSq u/L
  have hB u : 0≤B u:=div_nonneg (GaussianNorm.normSq_nonneg _) hL.le
  have hEq u : L*B u=GaussianNorm.normSq u := mul_div_cancel₀ _ hL.ne'
  constructor
  · intro u hu
    have hm:=gaussian_tilt hG hP (rankMeans u e)
    have hcap:=capK d L hL hcut (fun r=>tiltedMean G T (rankMeans u e r))
    let P:=scoreLaw G A (rankMeans u e)
    have err:=upperTail P (a := L*c.score c.point) (h := 1) zero_lt_one (div_nonneg hK.le (sqrt_nonneg _)) hm.1
      (hm.2 ▸ hcap)
    have hs:=mul_le_mul_of_nonneg_left (nom (B u) (hB _)) hL.le
    have hg : cumulant G T (rankMeans u e)-1*(L*c.score c.point)≤ -L+dN := by
      rw [rank_cumulant,Fintype.card_fin];dsimp only [dN]
      nlinarith only [hs,hEq u,pert T,mul_le_mul_of_nonneg_left hu c.slope_pos.le,
        congrArg (fun z=>z*biasCoeff G T e) (hEq u),congrArg (fun z=>z*c.slope) (hEq u)]
    calc
      _ ≤ K/√L*exp (cumulant G T (rankMeans u e)-1*(L*c.score c.point))/1 := err
      _ ≤ K/√L*exp (-L+dN)/1 := by gcongr
      _ = N/√L*exp (-L) := by rw [exp_add];dsimp [N];ring
      _ ≤ _ := by gcongr;exact le_max_left _ _
  · intro u
    have hm:=gaussian_tilt hG hQ (rankMeans u f)
    have hcap:=capJ d L hL hcut (fun r=>tiltedMean G V (rankMeans u f r))
    let P:=scoreLaw G A (rankMeans u f)
    have err:=lowerTail P (a := L*c.score c.point) c.ratio_pos (div_nonneg hJ.le (sqrt_nonneg _)) hm.1
      (hm.2 ▸ hcap)
    have hs:=mul_le_mul_of_nonneg_left (comp (B u) (hB _)) hL.le
    have hg : cumulant G V (rankMeans u f)+c.ratio*(L*c.score c.point)≤ -L+dC := by
      rw [rank_cumulant,Fintype.card_fin];dsimp only [dC]
      nlinarith only [hs,pert V,congrArg (fun z=>z*biasCoeff G V f) (hEq u)]
    calc
      _ ≤ J/√L*exp (cumulant G V (rankMeans u f)+c.ratio*(L*c.score c.point))/c.ratio := err
      _ ≤ J/√L*exp (-L+dC)/c.ratio := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hg) (by positivity)) c.ratio_pos.le
      _ = W/√L*exp (-L) := by rw [exp_add];dsimp [W];ring
      _ ≤ _ := by gcongr;exact le_max_right _ _

end
end ConfidenceBalls.Contact
