module

public import ConfidenceBalls.Contact
public import ConfidenceBalls.GaussianNorm
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! A sum of independent squared Gaussian coordinates has the required
gamma law. The local moment-generating identity is transferred to the
imaginary axis by analytic continuation. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

noncomputable section

private theorem law_of_mgf_halfline {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω→ℝ} {Y : Ω'→ℝ} (hX : Measurable X) (hY : Measurable Y) {r : ℝ} (hr : 0<r)
    (h : ∀ t<r,mgf X μ t=mgf Y ν t ∧ 0<mgf X μ t) : μ.map X=ν.map Y := by
  let U:=Complex.re ⁻¹' Iio r
  have hx : Iio r⊆interior (integrableExpSet X μ) :=
    interior_maximal (fun t ht=>mgf_pos_iff.mp (h t ht).2) isOpen_Iio
  have hy : Iio r⊆interior (integrableExpSet Y ν) :=
    interior_maximal (fun t ht=>mgf_pos_iff.mp ((h t ht).1 ▸ (h t ht).2)) isOpen_Iio
  have ax : AnalyticOnNhd ℂ (complexMGF X μ) U := analyticOnNhd_complexMGF.mono (fun _ hz=>hx hz)
  have ay : AnalyticOnNhd ℂ (complexMGF Y ν) U := analyticOnNhd_complexMGF.mono (fun _ hz=>hy hz)
  have hf : ∃ᶠ t : ℝ in 𝓝[≠] 0,complexMGF X μ t=complexMGF Y ν t := by
    apply Filter.Eventually.frequently
    filter_upwards [(gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds] with t ht
    rw [complexMGF_ofReal,complexMGF_ofReal,(h t ht).1]
  have hc : ∃ᶠ z : ℂ in 𝓝[≠] 0,complexMGF X μ z=complexMGF Y ν z := by
    rw [frequently_iff_seq_forall] at hf ⊢
    obtain ⟨x,xt,xe⟩:=hf
    refine ⟨fun n=>(x n:ℂ),?_,fun n=>xe n⟩
    rw [tendsto_nhdsWithin_iff] at xt ⊢
    exact ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp xt.1,by simpa using xt.2⟩
  have eqU:=AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq ax ay ((convex_Iio r).linear_preimage Complex.reLm).isPreconnected
    (z₀ := 0) (by exact hr) hc
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_mul_I hX.aemeasurable,← complexMGF_mul_I hY.aemeasurable]
  exact eqU (by simpa [U] using hr)

private theorem gamma_exp_factor {a r t : ℝ} (hr : 0<r) (ht : t<r) (x : ℝ) :
    exp (t*x)*gammaPDFReal a r x =
      exp (a*(log r-log (r-t)))*gammaPDFReal a (r-t) x := by
  by_cases hx : 0≤x
  · simp only [gammaPDFReal,ite_eq_left hx,rpow_def_of_pos hr,rpow_def_of_pos (sub_pos.mpr ht)]
    have he : exp (t*x)*exp (log r*a)*exp (-(r*x))=
        exp (a*(log r-log (r-t)))*exp (log (r-t)*a)*exp (-((r-t)*x)) := by
      simp only [← exp_add];congr 1;ring
    linear_combination he * (x^(a-1)/Gamma a)
  · simp [gammaPDFReal,hx]

theorem gamma_mgf {a r t : ℝ} (ha : 0<a) (hr : 0<r) (ht : t<r) :
    mgf id (gammaMeasure a r) t=exp (a*(log r-log (r-t))) := by
  let c:=exp (a*(log r-log (r-t)))
  have he (x : ℝ) : ENNReal.ofReal (exp (t*x))*gammaPDF a r x=ENNReal.ofReal c*gammaPDF a (r-t) x := by
    rw [gammaPDF,gammaPDF,← ENNReal.ofReal_mul (exp_nonneg _),← ENNReal.ofReal_mul (exp_nonneg _),gamma_exp_factor hr ht]
  rw [mgf,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _=>(exp_pos _).le) (by fun_prop)]
  simp only [id_eq]
  have hm : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [gammaMeasure,lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  change (∫⁻x, gammaPDF a r x*ENNReal.ofReal (exp (t*x))).toReal=_
  simp_rw [mul_comm (gammaPDF a r _),he]
  have hm' : Measurable (gammaPDF a (r-t)) := (measurable_gammaPDFReal ..).ennreal_ofReal
  rw [lintegral_const_mul _ hm',
    lintegral_gammaPDF_eq_one ha (sub_pos.mpr ht),mul_one,ENNReal.toReal_ofReal (exp_nonneg _)]

/-- This positive-scale statement applies directly to the nonzero
eigencomponent of the tilted quadratic score. -/
theorem gaussian_squares_law (ι : Type*) [Fintype ι] [Nonempty ι] {q : ℝ} (hq : 0<q) :
    (GaussianNorm.law (0 : ι→ℝ)).map (fun x=>q*GaussianNorm.normSq x)=
      gammaMeasure ((Fintype.card ι:ℝ)/2) (1/(2*q)) := by
  let a:=(Fintype.card ι:ℝ)/2
  let r:=1/(2*q)
  have ha : 0<a := by dsimp [a];positivity
  have hr : 0<r := by dsimp [r];positivity
  let _:=isProbabilityMeasure_gammaMeasure ha hr
  change _=gammaMeasure a r
  rw [← Measure.map_id (μ := gammaMeasure a r)]
  apply law_of_mgf_halfline (r := r) (by unfold GaussianNorm.normSq;fun_prop) measurable_id hr
  intro t ht
  let v:=r/(r-t)
  have hv : 0<v := div_pos hr (sub_pos.mpr ht)
  let v' : ℝ≥0 := ⟨v,hv.le⟩
  have hp : 0<v' := by exact_mod_cast hv
  have ht' : Radial.optimalTilt v'=t*q := by
    change (1-v⁻¹)/2=t*q
    dsimp [v,r];field_simp;ring
  have he:=GaussianNorm.quadratic_moment (0 : ι→ℝ) hp
  rw [ht'] at he
  change _=exp ((Fintype.card ι:ℝ)*log v/2+(v-1)*GaussianNorm.normSq (0:ι→ℝ)/2) at he
  have hh : mgf (fun x=>q*GaussianNorm.normSq x) (GaussianNorm.law (0 : ι→ℝ)) t=exp (a*(log r-log (r-t))) := by
    change (∫x,exp (t*(q*GaussianNorm.normSq x)) ∂_)=_
    simp only [← mul_assoc,he]
    simp [v,GaussianNorm.normSq,a,log_div hr.ne' (sub_pos.mpr ht).ne']
    ring
  exact ⟨hh.trans (gamma_mgf ha hr ht).symm,hh ▸ exp_pos _⟩

end
end ConfidenceBalls.Contact
