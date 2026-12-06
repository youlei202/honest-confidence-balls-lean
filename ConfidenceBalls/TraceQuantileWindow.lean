module

public import ConfidenceBalls.TraceQuantileCoordinates

/-! Positive tilted probability of a window with width εL. All constants
in the bound depend only on ε, uniformly over ranks, variances, and means. -/

@[expose] public section

namespace ConfidenceBalls.TraceQuantile

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

noncomputable section

def coordFloor (δ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (2*δ*gaussianPDFReal 0 1 2)

private theorem floor_le (M : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    coordFloor δ ≤ gaussianReal M 1 (Icc (root M-δ) (root M+δ)) := by
  let J := Icc (root M-δ) (root M+δ)
  have hJ : IsFiniteMeasure (volume.restrict J) := inferInstanceAs (IsFiniteMeasure (volume.restrict (Icc _ _)))
  let _ := hJ
  have hf (x : ℝ) (hx : x ∈ J) : gaussianPDFReal 0 1 2 ≤ gaussianPDFReal M 1 x := by
    have hr := abs_le.mp (root_close M)
    have hxx : |x-M| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hs : (x-M)^2 ≤ 2^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hxx 2
    unfold gaussianPDFReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    norm_num
    linarith
  have hm := integral_mono_ae (μ := volume.restrict J) (integrable_const (gaussianPDFReal 0 1 2))
    (integrable_gaussianPDFReal M 1).restrict ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hf))
  rw [gaussianReal_apply_eq_integral _ one_ne_zero]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ∫ _ in J, gaussianPDFReal 0 1 2 := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : root M-δ ≤ root M+δ),smul_eq_mul]
      ring
    _ ≤ _ := hm

private theorem floor_pos {δ : ℝ} (hδ : 0 < δ) : 0 < coordFloor δ :=
  ENNReal.ofReal_pos.mpr (mul_pos (by positivity) (gaussianPDFReal_pos _ _ _ one_ne_zero))

private theorem floor_le_one {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) : coordFloor δ ≤ 1 :=
  (floor_le 0 hδ hδ').trans prob_le_one

variable {ι : Type*} [Fintype ι]

def smallWindow (W M : ι → ℝ) (r : ℝ) :=
  {z : ι → ℝ | |Spectral.squared W z - TraceTails.mean W M| ≤ r}

private theorem small_mass (W M : ι → ℝ) {r C : ℝ} (hW : ∀ i, 0 ≤ W i) (hC : ∀ i, W i ≤ C)
    (hC0 : 0 ≤ C) (hr : 2*√(TraceTails.varianceTerm W M*2)+4*C ≤ r) :
    ENNReal.ofReal (1/2) ≤ (GaussianNorm.law M) (smallWindow W M r) := by
  let μ := GaussianNorm.law M
  let A := {z | TraceTails.mean W M+2*√(TraceTails.varianceTerm W M*2)+2*C*2 < Spectral.squared W z}
  let B := {z | Spectral.squared W z < TraceTails.mean W M-2*√(TraceTails.varianceTerm W M*2)}
  have hA : μ.real A ≤ exp (-2) := TraceTails.upper_tail W M hW hC hC0 (by norm_num)
  have hB : μ.real B ≤ exp (-2) := TraceTails.lower_tail W M hW (by norm_num)
  have hd : (smallWindow W M r)ᶜ ⊆ A ∪ B := by
    intro z hz
    change ¬|Spectral.squared W z-TraceTails.mean W M| ≤ r at hz
    by_cases h : z ∈ A
    · exact Or.inl h
    · right
      change Spectral.squared W z < _
      have hn : Spectral.squared W z ≤ TraceTails.mean W M+2*√(TraceTails.varianceTerm W M*2)+2*C*2 := le_of_not_gt h
      by_contra! hlow
      apply hz
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hm : MeasurableSet (smallWindow W M r) := measurableSet_le
    (show Measurable (fun z => |Spectral.squared W z - TraceTails.mean W M|) by fun_prop) measurable_const
  have hbad := (measureReal_mono (μ := μ) hd).trans ((measureReal_union_le _ _).trans (add_le_add hA hB))
  have hs := probReal_add_probReal_compl (μ := μ) hm
  have he : exp (-2:ℝ) ≤ 1/4 := by
    rw [exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have he2 : exp (2:ℝ)=exp 1*exp 1 := by rw [← exp_add]; norm_num
    rw [he2]
    nlinarith [add_one_le_exp (1:ℝ),sq_nonneg (exp 1-2)]
  rw [← ofReal_measureReal (μ := GaussianNorm.law M) (by finiteness)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- A fixed positive mass lies in an εL window under the correctly tilted
law, uniformly over all finite coordinate systems. -/
theorem window_mass {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ p : ℝ≥0∞, 0<p ∧ ∃ L₀ : ℝ, ∀ {ι : Type*} [Fintype ι] (a m : ι → ℝ)
      (_ : ∀ i, 0 ≤ a i) {h L : ℝ}, admissible a h → energy a m h = L → L₀ ≤ L →
      p ≤ (GaussianNorm.law (standardMean a m h))
        {z | |h*(Spectral.squared a (liftSample a h z)-center a m h)| ≤ ε*L} := by
  classical
  let c := (ε/100)^2
  let δ := ε/100
  have hc : 0<c := by dsimp [c]; positivity
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  let N := ⌈6/c⌉₊
  let p := (coordFloor δ)^N * ENNReal.ofReal (1/2)
  refine ⟨p,pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (floor_pos hδ).ne') (by norm_num)),1/c,?_⟩
  intro I _ a m ha h L hh hE hL
  let v := factor a h
  let w := weight a h
  let M := standardMean a m h
  let e (i : I) := coordCost (v i) (m i)
  have he (i : I) : 0 ≤ e i := coordCost_nonneg (factor_ge_one ha hh.1.le hh.2 i) _
  have hw (i : I) : 0 ≤ w i := by
    change 0 ≤ (factor a h i-1)/2
    linarith [factor_ge_one ha hh.1.le hh.2 i]
  have hev : ∑ i, e i=L := hE
  have hL0 : 0<L := (one_div_pos.mpr hc).trans_le hL
  have hcL : 1 ≤ c*L := by nlinarith [(div_le_iff₀ hc).mp hL]
  let big (i : I) := c*L ≤ w i
  let A := Subtype big
  let B := {i : I // ¬ big i}
  have hSplit : (∑ i : A, e i)+(∑ i : B, e i)=L := (Fintype.sum_subtype_add_sum_subtype big e).trans hev
  have hEA : (∑ i : A, e i) ≤ L := by linarith [Finset.sum_nonneg (s := Finset.univ) (fun (i:B) _ => he i)]
  have hEB : (∑ i : B, e i) ≤ L := by linarith [Finset.sum_nonneg (s := Finset.univ) (fun (i:A) _ => he i)]
  have hA (i : A) : 1≤w i := hcL.trans i.2
  have hB (i : B) : w i ≤ c*L := le_of_lt (not_le.mp i.2)
  have hcard : Fintype.card A ≤ N := by
    have H := Finset.sum_le_sum (s := Finset.univ) (f := fun _ : A => c*L) (g := fun i : A => 6*e i)
      (fun i _ => (show c*L ≤ w i from i.2).trans (big_weight (factor_ge_one ha hh.1.le hh.2 i) (hA i)))
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at H
    have hc' : (Fintype.card A:ℝ)*c ≤ 6 := le_of_mul_le_mul_right
      (show (Fintype.card A:ℝ)*c*L ≤ 6*L by nlinarith [H,hEA]) hL0
    exact_mod_cast ((le_div_iff₀ hc).mpr hc').trans (Nat.le_ceil (6/c))
  let J (i : A) := Icc (root (M i)-δ) (root (M i)+δ)
  let box := univ.pi J
  have hb : (coordFloor δ)^N ≤ (GaussianNorm.law (fun i : A => M i)) box := by
    apply (pow_le_pow_of_le_one (zero_le : 0 ≤ coordFloor δ) (floor_le_one hδ.le hδ1) hcard).trans
    unfold GaussianNorm.law
    rw [Measure.pi_pi]
    calc
      _ = ∏ _ : A, coordFloor δ := by simp
      _ ≤ _ := Finset.prod_le_prod fun i _ => floor_le (M i) hδ.le hδ1
  let W (i : B) := w i
  let S := smallWindow W (fun i : B => M i) (ε*L/2)
  have hvar : TraceTails.varianceTerm W (fun i : B => M i) ≤ 9*c*L^2 := by
    calc
      _ ≤ ∑ i : B, (3*(1+2*c*L))*e i := by
        apply Finset.sum_le_sum
        intro i _
        apply (coord_variance (m := m i) (factor_ge_one ha hh.1.le hh.2 i)).trans
        apply mul_le_mul_of_nonneg_right _ (he i)
        change 3*factor a h i ≤ _
        have hvw : factor a h i=1+2*w i := by dsimp [w,weight];ring
        rw [hvw]
        linarith [hB i]
      _ ≤ 3*(1+2*c*L)*L := by rw [← Finset.mul_sum]; gcongr
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hcL hL0.le]
  have hrad : 2*√(TraceTails.varianceTerm W (fun i : B => M i)*2)+4*(c*L) ≤ ε*L/2 := by
    have ht : √(TraceTails.varianceTerm W (fun i : B => M i)*2) ≤ 5*(ε/100)*L := by
      apply (sqrt_le_left (by positivity)).mpr
      dsimp [c] at hvar
      nlinarith only [hvar,sq_nonneg (ε*L)]
    have hc' : c ≤ ε/100 := by dsimp [c]; nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε')]
    nlinarith [mul_le_mul_of_nonneg_right hc' hL0.le]
  have hs : ENNReal.ofReal (1/2) ≤ GaussianNorm.law (fun i : B => M i) S :=
    small_mass W _ (fun i => hw i) hB (mul_nonneg hc.le hL0.le) hrad
  let φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) big
  have hφ : MeasurePreserving φ (GaussianNorm.law M)
      ((GaussianNorm.law (fun i : A => M i)).prod (GaussianNorm.law (fun i : B => M i))) :=
    measurePreserving_piEquivPiSubtypeProd _ big
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hS : MeasurableSet S := measurableSet_le
    (show Measurable (fun z => |Spectral.squared W z-TraceTails.mean W (fun i : B => M i)|) by fun_prop)
    measurable_const
  have hmass := (mul_le_mul' hb hs).trans_eq (Measure.prod_prod box S).symm
  apply hmass.trans
  rw [← hφ.measure_preimage (hbox.prod hS).nullMeasurableSet]
  apply measure_mono
  intro z hz
  have hlarge (i : A) : |z i-root (M i)| ≤ δ := by
    have hzi := hz.1 i (mem_univ i)
    change root (M i)-δ ≤ z i ∧ z i ≤ root (M i)+δ at hzi
    exact abs_le.mpr ⟨by linarith [hzi.1],by linarith [hzi.2]⟩
  let D (i : I) := w i*((z i)^2-(1+(M i)^2))
  have hsum : |∑ i : A, D i| ≤ 40*δ*L := calc
    _ ≤ ∑ i : A, |D i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : A, 40*δ*e i := Finset.sum_le_sum fun i _ => near_root (factor_ge_one ha hh.1.le hh.2 i)
      (hA i) hδ.le hδ1 (hlarge i)
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
  have hsmall : |∑ i : B, D i| ≤ ε*L/2 := by
    have H := hz.2
    change |(∑ i : B, w i*(z i)^2) - ∑ i : B, w i*(1+(M i)^2)| ≤ ε*L/2 at H
    simpa [D,mul_sub,Finset.sum_sub_distrib] using H
  change |h*(Spectral.squared a (liftSample a h z)-center a m h)| ≤ ε*L
  rw [centered_statistic a m hh.2]
  change |∑ i, D i| ≤ ε*L
  rw [← Fintype.sum_subtype_add_sum_subtype big D]
  have H := (abs_add_le _ _).trans (add_le_add hsum hsmall)
  exact H.trans (by dsimp [δ]; nlinarith [mul_nonneg hε.le hL0.le])

end
end ConfidenceBalls.TraceQuantile
