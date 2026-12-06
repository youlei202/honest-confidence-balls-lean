module

public import ConfidenceBalls.GaussianOrbitSlack

/-! A uniform change-of-length bound for diagonal nominal Grams. Reducing
each diagonal entry by a common small amount changes the cost by a
vanishing amount even if other entries diverge. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

def scaleCols (u : ι→ℝ) (M : Matrix η ι ℝ) : Matrix η ι ℝ:=fun r i=>u i*M r i

omit [Fintype ι] [DecidableEq ι] [DecidableEq η] in
theorem scaleCols_gram (u : ι→ℝ) (M : Matrix η ι ℝ) (i j : ι) :
    Studies.diagGram (scaleCols u M) i j=(u i*u j)*Studies.diagGram M i j := by
  change (∑r,(u i*M r i)*(u j*M r j))=(u i*u j)*(∑r,M r i*M r j)
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro r _;ring

private theorem root_ratio {x a : ℝ} (hx : 0≤x) (ha : 0<a) :
    let u:=√x/√(x+a^2)
    u^2*(x+a^2)=x ∧ (1-u)^2*(x+a^2)≤a^2 := by
  let v:=√(x+a^2)
  let w:=√x
  have hv : 0<v:=sqrt_pos.mpr (by positivity)
  have he : v^2=x+a^2:=sq_sqrt (by positivity)
  have hf : w^2=x:=sq_sqrt hx
  have hd : w≤v:=sqrt_le_sqrt (by nlinarith)
  change (w/v)^2*(x+a^2)=x ∧ (1-w/v)^2*(x+a^2)≤a^2
  rw [← he]
  constructor
  · field_simp [hv.ne'];exact hf
  · have hb : (1-w/v)^2*v^2=(v-w)^2:=by field_simp
    rw [hb]
    nlinarith [mul_nonneg (sqrt_nonneg x) (sub_nonneg.mpr hd)]

omit [DecidableEq η] in
theorem reduce_lengths {a : ℝ} (ha : 0<a) (x : ι→ℝ) (hx : ∀j,0≤x j)
    (M : Matrix η ι ℝ) (hM : Studies.diagGram M=diagonal (fun j=>x j+a^2)) :
    ∃ M' : Matrix η ι ℝ,Studies.diagGram M'=diagonal x ∧
      Orbit.squaredDifference M M'≤(Fintype.card ι:ℝ)*a^2 := by
  let u (j : ι):=√(x j)/√(x j+a^2)
  refine ⟨scaleCols u M,?_,?_⟩
  · ext i j;rw [scaleCols_gram,hM]
    by_cases h : i=j
    · subst j;simpa only [diagonal_apply_eq,u,pow_two] using (root_ratio (hx i) ha).1
    · simp [diagonal_apply_ne _ h]
  · have hcol (j : ι) : (∑r,(M r j-scaleCols u M r j)^2)≤a^2 := by
      have hsum : (∑r,(M r j-scaleCols u M r j)^2)=(1-u j)^2*Studies.diagGram M j j := by
        change _=(1-u j)^2*(∑r,M r j*M r j)
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro r _;unfold scaleCols;ring
      rw [hsum,hM,diagonal_apply_eq];exact (root_ratio (hx j) ha).2
    simpa only [Orbit.squaredDifference,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _=>hcol j)

omit [DecidableEq ι] [DecidableEq η] in
theorem displacement_triangle {a : ℝ} (ha : 0<a) (Y M Z : Matrix η ι ℝ) :
    Orbit.squaredDifference Y Z≤(1+a)*Orbit.squaredDifference Y M+(1+a⁻¹)*Orbit.squaredDifference M Z := by
  have each (x y : ℝ) : (x+y)^2≤(1+a)*x^2+(1+a⁻¹)*y^2 := by
    apply (mul_le_mul_iff_right₀ ha).mp
    have hh : a*a⁻¹=1:=mul_inv_cancel₀ ha.ne'
    nlinarith [sq_nonneg (a*x-y),show a*a⁻¹*y^2=y^2 by rw [hh,one_mul]]
  unfold Orbit.squaredDifference
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum;intro i _
  apply Finset.sum_le_sum;intro r _
  simpa only [sub_add_sub_cancel] using each (Y r i-M r i) (M r i-Z r i)

theorem diagonal_stability {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1) {τ a : ℝ}
    (hτ : 0<τ) (ha : 0<a) (ha1 : a≤1) (x : ι→ℝ) (hx : ∀j,0≤x j) :
    configurationValue G τ (diagonal (fun j=>x j+a^2))≤(1+((Fintype.card ι:ℝ)+1)*a)*configurationValue G τ (diagonal x) := by
  let k:=(Fintype.card ι:ℝ)
  let Q:=1+(k+1)*a
  have hk : 0≤k:=Nat.cast_nonneg _
  have hQ : 1≤Q:=by dsimp only [Q];nlinarith
  have hpd : (diagonal (fun j=>x j+a^2)).PosSemidef:=Matrix.PosSemidef.diagonal (fun j=>add_nonneg (hx j) (sq_nonneg _))
  obtain ⟨⟨S,hj,⟨T,Y,M,hT,hY,hM,hc⟩,hs⟩,_⟩:=attained_configuration hG hwhite hτ hpd
  obtain ⟨Z,hZ,hz⟩:=reduce_lengths ha x hx M hM
  have hdiag : diagnosticAccept τ Q (diag S) (diagonal x) := by
    refine ⟨T,Y,Z,hT,hY,hZ,?_⟩
    have hdiff:=displacement_triangle ha Y M Z
    have ht:=cost_nonneg Matrix.PosDef.one hT hτ
    have he:=mul_le_mul_of_nonneg_left hc (by linarith : 0≤1+a)
    have hh:=mul_le_mul_of_nonneg_left hz (by positivity : 0≤1+a⁻¹)
    have hm : (1+a⁻¹)*(k*a^2)=k*(a^2+a):=by field_simp
    change Orbit.squaredDifference M Z≤k*a^2 at hz
    change (1+a⁻¹)*Orbit.squaredDifference M Z≤(1+a⁻¹)*(k*a^2) at hh
    rw [hm] at hh
    have hsq : a^2≤a:=by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)]
    dsimp only [Q]
    nlinarith [mul_le_mul_of_nonneg_left hsq hk,mul_nonneg ha.le ht]
  have hJ : jointAccept (anchorOnly ι) G τ Q S:=by
    obtain ⟨W,hw,hi,hh⟩:=hj;exact ⟨W,hw,hi,hh.trans hQ⟩
  rw [← hs]
  exact relaxed_configuration hG hwhite hτ hQ hJ (Matrix.PosSemidef.diagonal hx) hdiag

end
end ConfidenceBalls.MultiFace
