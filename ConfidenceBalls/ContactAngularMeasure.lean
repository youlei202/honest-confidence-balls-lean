module

public import ConfidenceBalls.ContactSignedAxis
public import ConfidenceBalls.ContactAngularLower

/-! Exact change of measure on the axial normal coordinate and the
perpendicular chi-square component of a Gaussian direction. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

def tiltedAxes (k : ℕ) (u q : ℝ):=(gaussianReal u 1).prod (gammaMeasure ((k:ℝ)/2) (1/(2*q)))

def axisLog (k : ℕ) (u q : ℝ) (p : ℝ×ℝ) :=
  -u*p.1+u^2/2+(k:ℝ)/2*log q+(q⁻¹-1)*p.2/2

private theorem mean_shift_density (u : ℝ) :
    gaussianReal 0 1=(gaussianReal u 1).withDensity (fun x=>ENNReal.ofReal (exp (-u*x+u^2/2))) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,gaussianReal_of_var_ne_zero _ one_ne_zero,← withDensity_mul volume (measurable_gaussianPDF u 1) (g:=fun x=>ENNReal.ofReal (exp (-u*x+u^2/2))) (by fun_prop)]
  congr 1;funext x
  change ENNReal.ofReal (gaussianPDFReal 0 1 x)=ENNReal.ofReal (gaussianPDFReal u 1 x)*ENNReal.ofReal (exp (-u*x+u^2/2))
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
  congr 1
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,mul_assoc,←exp_add]
  congr 2;ring

private theorem chi_scale_density {q : ℝ} (hq : 0<q) {a : ℝ} (ha : 0<a) :
    gammaMeasure a (1/2)=(gammaMeasure a (1/(2*q))).withDensity
      (fun y=>ENNReal.ofReal (exp (a*log q+(q⁻¹-1)*y/2))) := by
  let r : ℝ:=1/2
  let s:=1/(2*q)
  have hr : 0<r:=by norm_num [r]
  have hs : 0<s:=by dsimp only [s];positivity
  have he : log r=log s+log q:=by
    rw [←log_mul hs.ne' hq.ne'];congr 1;dsimp [r,s];field_simp
  have hsr : s-r=(q⁻¹-1)/2:=by dsimp [r,s];ring
  change gammaMeasure a r= (gammaMeasure a s).withDensity _
  rw [gammaMeasure,gammaMeasure,←withDensity_mul volume (f:=gammaPDF a s) (measurable_gammaPDFReal a s).ennreal_ofReal (g:=fun y=>ENNReal.ofReal (exp (a*log q+(q⁻¹-1)*y/2))) (by fun_prop)]
  congr 1;funext y
  change ENNReal.ofReal (gammaPDFReal a r y)=ENNReal.ofReal (gammaPDFReal a s y)*ENNReal.ofReal (exp (a*log q+(q⁻¹-1)*y/2))
  by_cases hy : 0≤y
  · have hb : 0≤gammaPDFReal a s y :=gammaPDFReal_nonneg ha hs y
    rw [←ENNReal.ofReal_mul hb]
    apply congrArg ENNReal.ofReal
    simp only [gammaPDFReal,ite_eq_left hy,rpow_def_of_pos hr,rpow_def_of_pos hs]
    have h : exp (log r*a)*exp (-(r*y))=exp (log s*a)*exp (-(s*y))*exp (a*log q+(q⁻¹-1)*y/2):=by
      simp only [←exp_add];congr 1;linear_combination a*he+y*hsr
    linear_combination h*(y^(a-1)/Gamma a)
  · simp [gammaPDFReal,hy]

theorem axial_change {k : ℕ} (hk : 0<k) (u : ℝ) {q : ℝ} (hq : 0<q) :
    axialLaw k=(tiltedAxes k u q).withDensity (fun p=>ENNReal.ofReal (exp (axisLog k u q p))) := by
  let _:=isProbabilityMeasure_gammaMeasure (a:=(k:ℝ)/2) (r:=1/(2*q)) (by positivity) (by positivity)
  rw [axialLaw,mean_shift_density u,chi_scale_density hq (by positivity),prod_withDensity (by fun_prop) (by fun_prop)]
  congr 1;funext p
  rw [← ENNReal.ofReal_mul (exp_nonneg _),←exp_add]
  congr 2;unfold axisLog;ring

theorem tilted_axes_map {k : ℕ} [NeZero k] (u : ℝ) {q : ℝ} (hq : 0<q) :
    MeasurePreserving (fun p : ℝ×ℝ=>(p.1+u,q*p.2)) (axialLaw k) (tiltedAxes k u q) := by
  have m : MeasurePreserving (fun x : ℝ=>x+u) (gaussianReal 0 1) (gaussianReal u 1):=by
    refine ⟨by fun_prop,?_⟩;simpa only [zero_add] using gaussianReal_map_add_const (μ:=0) (v:=1) u
  have g : MeasurePreserving (fun y : ℝ=>q*y) (gammaMeasure ((k:ℝ)/2) (1/2)) (gammaMeasure ((k:ℝ)/2) (1/(2*q))):=by
    have hg:=gaussian_squares_law (Fin k) (q:=1) zero_lt_one
    simp only [one_mul,mul_one,Fintype.card_fin] at hg
    refine ⟨by fun_prop,?_⟩
    rw [←hg,Measure.map_map (by fun_prop) (by unfold GaussianNorm.normSq;fun_prop)]
    simpa only [Function.comp_def,Fintype.card_fin] using gaussian_squares_law (Fin k) hq
  have hk : 0<(k:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  let _:=isProbabilityMeasure_gammaMeasure (a:=(k:ℝ)/2) (r:=1/2) (by positivity) (by norm_num)
  exact m.prod g

end
end ConfidenceBalls.Contact
