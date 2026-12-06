module

public import ConfidenceBalls.ContactThinAxes

/-! A central two-column Gaussian matrix has positive order-one-over-
square-root mass in a Gram box of unit normal width and square-root
tangential width. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

def pairWidth:=chiWidth+2

def pairBox {k : ℕ} (a b : ℝ) : Set ((Fin k→ℝ)×(Fin k→ℝ)):=
  {p | let d:=(k:ℝ)
       let x:=GaussianNorm.normSq p.1-d
       let y:=GaussianNorm.normSq p.2-d
       |a*x+b*y|≤max |a| |b| ∧ |x|≤pairWidth*√d ∧ |y|≤pairWidth*√d ∧ |p.1 ⬝ᵥ p.2|≤pairWidth*√d}

theorem measurable_pairBox {k : ℕ} (a b : ℝ) : MeasurableSet (pairBox (k:=k) a b):=by
  simp only [pairBox,GaussianNorm.normSq,dotProduct,Set.ofPred_and]
  exact (measurableSet_le (by fun_prop) measurable_const).inter ((measurableSet_le (by fun_prop) measurable_const).inter ((measurableSet_le (by fun_prop) measurable_const).inter (measurableSet_le (by fun_prop) measurable_const)))

def pairMass:=axisMass*chiDensityFloor thinWidth

theorem pairMass_pos : 0<pairMass:=mul_pos axisMass_pos (chiDensityFloor_pos _)

private theorem pair_mass_ordered {k : ℕ} (hk : 2<k) (hs : 2*thinWidth≤√(k:ℝ)) {a b : ℝ} (hb : b≠0) (hab : |a|≤|b|) :
    let μ:=GaussianNorm.law (0 : Fin (k+1)→ℝ)
    ENNReal.ofReal (pairMass/√(k:ℝ))≤μ.prod μ (pairBox a b) := by
  let _ : NeZero k:=⟨by omega⟩
  let μ:=GaussianNorm.law (0 : Fin (k+1)→ℝ)
  let d:=(k:ℝ)+1
  let S:={x : Fin (k+1)→ℝ | |GaussianNorm.normSq x-d|≤chiWidth*√d}
  have hm : MeasurableSet S:=by unfold S GaussianNorm.normSq;exact measurableSet_le (by fun_prop) measurable_const
  have hc:=chiWidth_pos
  have sk : √(k:ℝ)≤√d:=sqrt_le_sqrt (by dsimp only [d];linarith)
  have ss : 2*chiWidth≤√d:=by dsimp only [thinWidth] at hs;nlinarith only [hs,sk,hc]
  have dp : 0<d:=by dsimp only [d];positivity
  have s1 : 1≤√d:=one_le_sqrt.mpr (by dsimp only [d];linarith only [Nat.cast_nonneg (α:=ℝ) k])
  have hd : ((k+1:ℕ):ℝ)=d:=by push_cast;rfl
  have tcap : |a/b|≤1:=by rw [abs_div,div_le_one (abs_pos.mpr hb)];exact hab
  let c:=ENNReal.ofReal (2*axisMass*chiDensityFloor thinWidth/√(k:ℝ))
  have cond (x : Fin (k+1)→ℝ) (hx : x∈S) : c≤μ ((Prod.mk x) ⁻¹' pairBox a b):=by
    let r:=GaussianNorm.normSq x
    change |r-d|≤chiWidth*√d at hx
    have rpos : 0<r:=by nlinarith only [(abs_le.mp hx).1,mul_le_mul_of_nonneg_right ss (sqrt_nonneg d),sq_sqrt dp.le,dp]
    let E:=matchedAxes d r (a/b)
    have hpre : axialCoordinates x ⁻¹' E ⊆ (Prod.mk x) ⁻¹' pairBox a b:=by
      intro y hy
      let z:=x ⬝ᵥ y/√r
      change z∈Ioc (0:ℝ) 1 ∧ |z^2+(GaussianNorm.normSq y-z^2)-d+a/b*(r-d)|≤1 at hy
      have hy':=hy.2;rw [add_sub_cancel] at hy'
      have Hz : |x ⬝ᵥ y|≤√r:=by
        have hle : |z|≤1:=by rw [abs_of_pos hy.1.1];exact hy.1.2
        change |x ⬝ᵥ y/√r|≤1 at hle;rw [abs_div,abs_of_pos (sqrt_pos.mpr rpos),div_le_one (sqrt_pos.mpr rpos)] at hle;exact hle
      change _∈pairBox a b
      dsimp only [pairBox,Set.mem_ofPred_eq];rw [hd]
      change |a*(r-d)+b*(GaussianNorm.normSq y-d)|≤max |a| |b| ∧ |r-d|≤_ ∧ _ ∧ |x ⬝ᵥ y|≤_
      refine ⟨?_,?_,?_,?_⟩
      · have he : a*(r-d)+b*(GaussianNorm.normSq y-d)=b*(GaussianNorm.normSq y-d+(a/b)*(r-d)):=by field_simp;ring
        rw [he,abs_mul,max_eq_right hab];exact mul_le_of_le_one_right (abs_nonneg _) hy'
      · exact hx.trans (by dsimp only [pairWidth];gcongr;linarith)
      · have e := abs_sub (GaussianNorm.normSq y-d+(a/b)*(r-d)) ((a/b)*(r-d))
        rw [add_sub_cancel_right] at e
        have hprod:=((abs_mul (a/b) (r-d)).le.trans (mul_le_of_le_one_left (abs_nonneg _) tcap)).trans hx
        dsimp only [pairWidth];nlinarith only [e,hy',hprod,s1]
      · apply Hz.trans
        apply (sqrt_le_iff).mpr ⟨by dsimp only [pairWidth];positivity,?_⟩
        rw [mul_pow,sq_sqrt dp.le]
        have hr : r≤2*d:=by nlinarith only [(abs_le.mp hx).2,mul_le_mul_of_nonneg_right ss (sqrt_nonneg d),sq_sqrt dp.le,dp]
        have hW : 2≤pairWidth^2:=by dsimp only [pairWidth];nlinarith only [hc,sq_nonneg chiWidth]
        exact hr.trans (mul_le_mul_of_nonneg_right hW dp.le)
    have hmatched:=matched_axes_mass hk hs tcap hx
    rw [←signed_axis_law x rpos,Measure.map_apply (by unfold axialCoordinates GaussianNorm.normSq dotProduct;fun_prop) (measurable_matchedAxes ..)] at hmatched
    exact hmatched.trans (measure_mono hpre)
  have hmass:=ENNReal.ofReal_le_ofReal (norm_central_mass (Fin (k+1)))
  simp only [Fintype.card_fin,hd] at hmass
  change ENNReal.ofReal (1/2)≤ENNReal.ofReal (μ.real S) at hmass
  rw [ofReal_measureReal] at hmass
  change _≤μ.prod μ (pairBox a b)
  rw [Measure.prod_apply (measurable_pairBox ..)]
  calc
    _=ENNReal.ofReal (1/2)*c:=by rw [←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2)];unfold pairMass;congr 1;ring
    _≤μ S*c:=mul_le_mul' hmass le_rfl
    _=∫⁻_ in S,c ∂μ:=by simp [mul_comm]
    _≤∫⁻x in S,μ (Prod.mk x ⁻¹' (pairBox a b)) ∂μ:=setLIntegral_mono' hm cond
    _≤_:=setLIntegral_le_lintegral ..

theorem pair_box_mass {k : ℕ} (hk : 2<k) (hs : 2*thinWidth≤√(k:ℝ)) {a b : ℝ} (hne : a≠0 ∨ b≠0) :
    let μ:=GaussianNorm.law (0 : Fin (k+1)→ℝ)
    ENNReal.ofReal (pairMass/√(k:ℝ))≤μ.prod μ (pairBox a b) := by
  let μ:=GaussianNorm.law (0 : Fin (k+1)→ℝ)
  rcases le_total |a| |b| with h|h
  · have hb : b≠0:=by rintro rfl;simp only [abs_zero,abs_nonpos_iff] at h;exact hne.elim (fun hn=>hn h) (fun hn=>hn rfl)
    exact pair_mass_ordered hk hs hb h
  · have ha : a≠0:=by rintro rfl;simp only [abs_zero,abs_nonpos_iff] at h;exact hne.elim (fun hn=>hn rfl) (fun hn=>hn h)
    have eqn : Prod.swap ⁻¹' (pairBox (k:=k+1) a b)=pairBox b a:=by
      ext p;unfold pairBox;simp only [Set.mem_preimage,Set.mem_ofPred_eq,Prod.fst_swap,Prod.snd_swap]
      rw [add_comm,max_comm,dotProduct_comm];tauto
    have mp:=Measure.measurePreserving_swap (μ:=μ) (ν:=μ)
    change _≤μ.prod μ (pairBox a b)
    rw [←mp.map_eq,Measure.map_apply mp.measurable (measurable_pairBox ..),eqn]
    exact pair_mass_ordered hk hs ha h

end
end ConfidenceBalls.Contact
