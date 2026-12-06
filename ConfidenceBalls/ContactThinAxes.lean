module

public import ConfidenceBalls.ContactAngularIntegral

/-! A unit interval of a weighted difference of Gaussian squared
lengths has probability of order one over the square root of the
dimension, jointly with a bounded axial coordinate. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

theorem chi_interval {k : ℕ} (hk : 2<k) {D x : ℝ} (hD : 0≤D) (hs : 2*D≤√(k:ℝ))
    (h : ∀y∈Ioc x (x+1),|y-(k:ℝ)|≤D*√(k:ℝ)) :
    ENNReal.ofReal (chiDensityFloor D/√(k:ℝ))≤gammaMeasure ((k:ℝ)/2) (1/2) (Ioc x (x+1)) := by
  let c:=ENNReal.ofReal (chiDensityFloor D/√(k:ℝ))
  rw [gammaMeasure,withDensity_apply _ measurableSet_Ioc]
  calc
    c=∫⁻_ in Ioc x (x+1),c:=by simp [Real.volume_Ioc]
    _≤_:=setLIntegral_mono' measurableSet_Ioc (fun y hy=>ENNReal.ofReal_le_ofReal (chi_local_density hk hD hs (h y hy)))

def thinWidth:=2+2*chiWidth
def matchedAxes (d r t : ℝ) : Set (ℝ×ℝ):={p | p.1∈Ioc 0 1 ∧ |p.1^2+p.2-d+t*(r-d)|≤1}

theorem measurable_matchedAxes (d r t : ℝ) : MeasurableSet (matchedAxes d r t):=by
  change MeasurableSet (Prod.fst ⁻¹' Ioc (0:ℝ) 1 ∩ {p : ℝ×ℝ | |p.1^2+p.2-d+t*(r-d)|≤1})
  exact (measurableSet_Ioc.preimage measurable_fst).inter (measurableSet_le (by fun_prop) measurable_const)

theorem matched_axes_mass {k : ℕ} (hk : 2<k) (hs : 2*thinWidth≤√(k:ℝ)) {r t : ℝ} (ht : |t|≤1)
    (hr : |r-((k:ℝ)+1)|≤chiWidth*√((k:ℝ)+1)) :
    ENNReal.ofReal ((2*axisMass)*chiDensityFloor thinWidth/√(k:ℝ))≤axialLaw k (matchedAxes ((k:ℝ)+1) r t) := by
  let d:=(k:ℝ)+1
  let a:=(k:ℝ)/2
  have hk' : (2:ℝ)<(k:ℝ):=by exact_mod_cast hk
  have hc:=chiWidth_pos
  have hD : 0≤thinWidth:=by dsimp only [thinWidth];linarith
  have sk : 1≤√(k:ℝ):=one_le_sqrt.mpr (by linarith)
  have hd : √d≤2*√(k:ℝ):=by
    apply (sqrt_le_iff).mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg k)];dsimp only [d];linarith
  have hshift : |t*(r-d)|≤2*chiWidth*√(k:ℝ):=by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (hr.trans ((mul_le_mul_of_nonneg_left hd hc.le).trans_eq (by ring)))
  have band (z : ℝ) (hz : z∈Ioc (0:ℝ) 1) :
      ENNReal.ofReal (chiDensityFloor thinWidth/√(k:ℝ))≤gammaMeasure a (1/2) ((Prod.mk z) ⁻¹' (matchedAxes d r t)) := by
    let x:=d-t*(r-d)-z^2
    have hz2 : z^2≤1:=by nlinarith only [mul_le_mul_of_nonneg_left hz.2 hz.1.le,hz.2]
    apply (chi_interval hk hD hs (x:=x) ?_).trans (measure_mono ?_)
    · intro y hy
      have hl:=hy.1;have hu:=hy.2
      change d-t*(r-d)-z^2<y at hl
      change y≤d-t*(r-d)-z^2+1 at hu
      have hbudget : 2+2*chiWidth*√(k:ℝ)≤thinWidth*√(k:ℝ):=by dsimp only [thinWidth];nlinarith only [sk]
      rw [abs_le] at hshift ⊢
      dsimp only [d] at *
      constructor <;> linarith only [hshift.1,hshift.2,hl,hu,hbudget,hz2,sq_nonneg z]
    · intro y hy
      refine ⟨hz,abs_le.mpr ⟨?_,?_⟩⟩ <;> dsimp only [x] at hy <;> linarith only [hy.1,hy.2]
  let _:=isProbabilityMeasure_gammaMeasure (a:=a) (r:=1/2) (by dsimp only [a];linarith) (by norm_num)
  rw [axialLaw,Measure.prod_apply (measurable_matchedAxes ..)]
  let μ:=gaussianReal 0 1
  let c:=ENNReal.ofReal (chiDensityFloor thinWidth/√(k:ℝ))
  have he : 2*axisMass=μ.real (Ioc 0 1):=by dsimp only [axisMass,μ];ring
  calc
    _=∫⁻_ in Ioc 0 1,c ∂μ:=by
      rw [he,mul_div_assoc,ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal]
      simp [c,mul_comm]
    _≤∫⁻ z in Ioc 0 1,gammaMeasure a (1/2) ((Prod.mk z) ⁻¹' (matchedAxes d r t)) ∂μ:=setLIntegral_mono' measurableSet_Ioc band
    _≤_:=setLIntegral_le_lintegral ..

end
end ConfidenceBalls.Contact
