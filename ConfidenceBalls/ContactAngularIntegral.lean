module

public import ConfidenceBalls.ContactAngularBox

/-! A uniformly positive multiplicative lower bound for the spherical
Laplace integral. The bound is uniform on compact angular parameters
and retains the full exponential rate, even as the dimension grows. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

def axisMass:=(gaussianReal 0 1).real (Ioc 0 1)/2

theorem axisMass_pos : 0<axisMass:=by
  have hn : (gaussianReal 0 1) (Ioc 0 1)≠0:=by
    intro hz
    have hh:=gaussianReal_absolutelyContinuous' 0 (v:=1) one_ne_zero hz
    norm_num at hh
  exact div_pos (ENNReal.toReal_pos hn (measure_ne_top _ _)) (by norm_num)

private theorem axis_mass {k : ℕ} (hk : 0<k) :
    ENNReal.ofReal axisMass≤axialLaw k ((Ioc 0 1)×ˢ{x : ℝ | |x-(k:ℝ)|≤chiWidth*√(k:ℝ)}) := by
  let _:=isProbabilityMeasure_gammaMeasure (a:=(k:ℝ)/2) (r:=1/2) (by positivity) (by norm_num)
  rw [axialLaw,Measure.prod_prod]
  have hi:=ENNReal.ofReal_le_ofReal (chi_central_mass hk)
  rw [ofReal_measureReal] at hi
  rw [axisMass,div_eq_mul_inv,ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal]
  exact mul_le_mul' le_rfl (by convert hi using 1;norm_num)

theorem angular_integral {k : ℕ} [NeZero k] (hk : chiWidth≤√(k:ℝ)) {t : ℝ} (ht : 0≤t) :
    ENNReal.ofReal (axisMass*exp (((k:ℝ)+1)*Angular.envelope 1 t-t*(5+chiWidth)/2)) ≤
      ∫⁻ p,ENNReal.ofReal (exp (((k:ℝ)+1)*t*axialCosine p.1 p.2)) ∂axialLaw k := by
  let d:=(k:ℝ)+1
  let m:=cosineAt t
  let q:=1-m^2
  let u:=√d*m
  let T (p : ℝ×ℝ):=(p.1+u,q*p.2)
  let K:=exp (d*Angular.envelope 1 t-t*(5+chiWidth)/2)
  let f (p : ℝ×ℝ):=ENNReal.ofReal (exp (d*t*axialCosine p.1 p.2))
  have hf : Measurable f:=by unfold f axialCosine;fun_prop
  let h (p : ℝ×ℝ):=ENNReal.ofReal (exp (axisLog k u q p))*f p
  have hh : Measurable h:=by unfold h axisLog;fun_prop
  have hp := (cosine_stationary ht).2.2.1
  have hn:=Nat.pos_of_ne_zero (NeZero.ne k)
  have changeLaw : (∫⁻ p,f p ∂axialLaw k)=∫⁻ p,h (T p) ∂axialLaw k:=by
    conv_lhs => rw [axial_change hn u hp,lintegral_withDensity_eq_lintegral_mul _ (by unfold axisLog;fun_prop) hf]
    change (∫⁻p,h p ∂tiltedAxes k u q)=_
    have hm : MeasurePreserving T (axialLaw k) (tiltedAxes k u q):=tilted_axes_map (k:=k) u hp
    rw [←hm.map_eq,lintegral_map hh hm.measurable]
  let P:=(Ioc (0:ℝ) 1)×ˢ{x : ℝ | |x-(k:ℝ)|≤chiWidth*√(k:ℝ)}
  have hm : MeasurableSet P:=measurableSet_Ioc.prod (measurableSet_le (by fun_prop) measurable_const)
  have hs (p : ℝ×ℝ) (hP : p∈P) : ENNReal.ofReal K ≤ h (T p):=by
    dsimp only [h,f]
    rw [←ENNReal.ofReal_mul (exp_nonneg _),←exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    rw [add_comm (axisLog ..)];exact angular_rectangle hk ht hP.1 hP.2
  change ENNReal.ofReal (axisMass*K)≤∫⁻p,f p ∂axialLaw k
  rw [changeLaw,ENNReal.ofReal_mul axisMass_pos.le]
  calc
    _ ≤ axialLaw k P*ENNReal.ofReal K:=mul_le_mul' (axis_mass hn) le_rfl
    _ = ∫⁻_ in P,ENNReal.ofReal K ∂axialLaw k:=by simp [mul_comm]
    _≤∫⁻p in P,h (T p) ∂axialLaw k:=setLIntegral_mono' hm hs
    _≤_:=setLIntegral_le_lintegral ..

theorem spherical_integral {k : ℕ} [NeZero k] (hk : chiWidth≤√(k:ℝ)) (w : Fin (k+1)→ℝ)
    (hw : 0<GaussianNorm.normSq w) {R : ℝ} (hR : 0≤R) :
    let d:=(k:ℝ)+1
    let t:=R*√(GaussianNorm.normSq w)/d
    ENNReal.ofReal (axisMass*exp (d*Angular.envelope 1 t-t*(5+chiWidth)/2))≤
      ∫⁻ z,ENNReal.ofReal (exp (R*(w ⬝ᵥ z)/√(GaussianNorm.normSq z))) ∂GaussianNorm.law (0 : Fin (k+1)→ℝ) := by
  dsimp only
  let d:=(k:ℝ)+1
  let s:=√(GaussianNorm.normSq w)
  let t:=R*s/d
  let f (p : ℝ×ℝ):=ENNReal.ofReal (exp (d*t*axialCosine p.1 p.2))
  have he : (∫⁻p,f p ∂axialLaw k)=∫⁻z,ENNReal.ofReal (exp (R*(w ⬝ᵥ z)/√(GaussianNorm.normSq z))) ∂GaussianNorm.law (0 : Fin (k+1)→ℝ) := by
    rw [←signed_axis_law w hw,lintegral_map (by unfold f axialCosine;fun_prop) (by unfold axialCoordinates GaussianNorm.normSq dotProduct;fun_prop)]
    apply lintegral_congr;intro z
    simp only [f,axialCosine,axialCoordinates,add_sub_cancel]
    congr 2
    change d*(R*s/d)*((w ⬝ᵥ z/s)/√(GaussianNorm.normSq z))=_
    have hd : 0<d:=by dsimp only [d];positivity
    have hs : 0<s:=sqrt_pos.mpr hw
    field_simp [hd.ne',hs.ne']
  rw [←he]
  exact angular_integral hk (div_nonneg (mul_nonneg hR (sqrt_nonneg _)) (by positivity))

end
end ConfidenceBalls.Contact
