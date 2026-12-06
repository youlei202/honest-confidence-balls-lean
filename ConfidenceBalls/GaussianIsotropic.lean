module

public import ConfidenceBalls.GaussianPower
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.CharacteristicFunction

/-! Gaussian power bounds in Euclidean coordinates, with arbitrary translations
and a common change of units. -/

@[expose] public section

namespace ConfidenceBalls.GaussianIsotropic

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

def affine {d : ℕ} (m : Vec d) (c : ℝ) : Measure (Vec d) :=
  (stdGaussian (Vec d)).map (fun x => m+c • x)

instance {d : ℕ} (m : Vec d) (c : ℝ) : IsProbabilityMeasure (affine m c) :=
  ⟨by rw [affine,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]⟩

theorem product_law {d : ℕ} (m : Vec d) {v : ℝ≥0} :
    (GaussianPower.law (fun i => m i) v).map (WithLp.toLp 2) = affine m (sqrt v) := by
  let f (x : Fin d → ℝ) (i : Fin d) := m i+sqrt v * x i
  have hf : MeasurePreserving f (GaussianPower.law 0 1) (GaussianPower.law (fun i => m i) v) := by
    refine measurePreserving_pi _ _ (f := fun i x => m i+sqrt v*x) ?_
    intro i
    refine ⟨by fun_prop,?_⟩
    rw [show (fun x : ℝ => m i+sqrt v*x) = (fun x => m i+x) ∘ (sqrt (v:ℝ)*·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add]
    simp
  rw [← hf.map_eq,Measure.map_map (by fun_prop) hf.measurable,affine,← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem affine_map {d : ℕ} (a m : Vec d) (c t : ℝ) :
    (affine m t).map (fun x => a+c • x) = affine (a+c • m) (c*t) := by
  rw [affine,affine,Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [smul_add,smul_smul,add_assoc]

private theorem map_standard_pair {d : ℕ} (u v : ℝ) :
    ((stdGaussian (Vec d)).prod (stdGaussian (Vec d))).map
      (fun p => u • p.1 + v • p.2) =
    (((stdGaussian (Vec d)).map (u • ·)).prod ((stdGaussian (Vec d)).map (v • ·))).map
      (fun p => p.1 + p.2) := by
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem sum_standard {d : ℕ} (u v c : ℝ) (hc : u^2+v^2 = c^2) :
    ((stdGaussian (Vec d)).prod (stdGaussian (Vec d))).map (fun p => u • p.1+v • p.2) =
      (stdGaussian (Vec d)).map (c • ·) := by
  rw [map_standard_pair]
  apply Measure.ext_of_charFun
  rw [charFun_map_add_prod_eq_mul]
  funext t
  simp only [Pi.mul_apply,charFun_map_smul,charFun_stdGaussian,← Complex.exp_add,norm_smul,
    Complex.ofReal_mul,Real.norm_eq_abs,mul_pow,← Complex.ofReal_pow,sq_abs]
  have h : (u:ℂ)^2+(v:ℂ)^2=(c:ℂ)^2 := by exact_mod_cast hc
  push_cast
  congr 1
  linear_combination -(‖t‖:ℂ)^2/2 * h

theorem transfer {d : ℕ} (p q : Vec d) {σ : ℝ} (hσ : 0 < σ) {v : ℝ≥0} (hv : 0 < v)
    {s : ℝ} (hs : 0 < s) (hh : 0 < 1-s*((v:ℝ)-1)) (z : ℝ) (f : Vec d → ℝ≥0∞)
    (hf : Measurable f) (hf1 : ∀ x, f x ≤ 1) :
    ∫⁻ x, f x ∂affine q (σ*sqrt v) ≤ ENNReal.ofReal (exp z) * (∫⁻ x, f x ∂affine p σ) +
      ENNReal.ofReal (exp (GaussianPower.logMoment v s d (‖q-p‖^2/σ^2) - s*z)) := by
  let m := σ⁻¹ • (q-p)
  let F (x : Fin d → ℝ) := p+σ • WithLp.toLp 2 x
  have hpush (b : Vec d) (w : ℝ≥0) :
      (GaussianPower.law (fun i => b i) w).map F = affine (p+σ • b) (σ*sqrt w) := by
    rw [← affine_map,← product_law,Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have h0 := hpush (0 : Vec d) 1
  have h1 := hpush m v
  have hm : p+σ • m=q := by simp [m,smul_smul,hσ.ne']
  have hn : GaussianNorm.normSq (fun i => m i) = ‖q-p‖^2/σ^2 := by
    rw [show GaussianNorm.normSq (fun i => m i) = ‖m‖^2 by
      simp [GaussianNorm.normSq,EuclideanSpace.real_norm_sq_eq]]
    simp [m,norm_smul,abs_of_pos hσ,mul_pow,div_eq_inv_mul]
  simp only [hm] at h1
  simp only [PiLp.zero_apply,smul_zero,add_zero,NNReal.coe_one,sqrt_one,mul_one] at h0
  rw [← h1,← h0,lintegral_map hf (by dsimp [F]; fun_prop),lintegral_map hf (by dsimp [F]; fun_prop)]
  simpa only [Fintype.card_fin,hn,Pi.zero_def] using
    GaussianPower.transfer (fun i => m i) hv hs hh z (fun x => f (F x))
      (hf.comp (by dsimp [F]; fun_prop)) (fun _ => hf1 _)

end
end ConfidenceBalls.GaussianIsotropic
