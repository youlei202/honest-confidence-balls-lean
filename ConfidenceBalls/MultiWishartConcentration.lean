module

public import ConfidenceBalls.MultiWishartTilt
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Moments.Variance

/-! A finite-sample concentration estimate for a Gaussian sample Gram
under the tilted law. Each centered covariance entry has finite variance. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory TraceGaussian
open scoped ENNReal Matrix

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

theorem row_eval {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (i : ι) :
    MeasurePreserving (fun x : ι → ℝ=>x i) (row T) (gaussianReal 0 (T i i).toNNReal) := by
  refine ⟨measurable_pi_apply _,?_⟩
  rw [row,Measure.map_map (measurable_pi_apply _) (by fun_prop)]
  exact (measurePreserving_eval_multivariateGaussian (μ := (0 : E ι)) hT (i := i)).map_eq

theorem mean_product {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (i j : ι) :
    ∫ x, x i*x j ∂row T = T i j := by
  let μ := multivariateGaussian (0 : E ι) T
  have he (k : ι) := measurePreserving_eval_multivariateGaussian (μ := (0 : E ι)) hT (i := k)
  have hi (k : ι) : MemLp (fun x : E ι=>x k) 2 μ :=
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 (T k k).toNNReal)).comp_measurePreserving (he k)
  have hm (k : ι) : ∫ x : E ι,x k ∂μ =0 := by
    have hh := he k
    have hmap := hh.map_eq
    change μ.map (fun x : E ι=>x k)=gaussianReal 0 (T k k).toNNReal at hmap
    have heq : ∫ x : E ι,x k ∂μ = ∫ y,y ∂gaussianReal 0 (T k k).toNNReal := by
      rw [← hmap,integral_map hh.measurable.aemeasurable (by fun_prop)]
    rw [heq,integral_id_gaussianReal]
  have hc := covariance_eval_multivariateGaussian (μ := (0:E ι)) hT i j
  change cov[fun x : E ι=>x i,fun x:E ι=>x j;μ]=T i j at hc
  rw [covariance_eq_sub (hi i) (hi j),hm i,zero_mul,sub_zero] at hc
  rw [row,integral_map (by fun_prop) (by fun_prop)]
  exact hc

theorem memLp_product {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (i j : ι) :
    MemLp (fun x : ι → ℝ=>x i*x j) 2 (row T) := by
  have he (k : ι) : MemLp (fun x : ι → ℝ=>x k) 4 (row T) :=
    (IsGaussian.memLp_id (gaussianReal 0 (T k k).toNNReal) 4 (by norm_num)).comp_measurePreserving (row_eval hT k)
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)];norm_num⟩
  exact (he i).mul (he j)

def box (H : Matrix ι ι ℝ) (ε : ℝ) : Set (Matrix ι ι ℝ) :=
  {Z | ∀ i j, |Z i j-H i j|≤ε}

omit [DecidableEq ι] in
theorem measurable_box (H : Matrix ι ι ℝ) (ε : ℝ) : MeasurableSet (box H ε) := by
  change MeasurableSet {Z : Matrix ι ι ℝ | ∀ i j, |Z i j-H i j|≤ε}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i=>MeasurableSet.iInter (fun j=>measurableSet_le
    (show Measurable (fun Z : Matrix ι ι ℝ=>|Z i j-H i j|) by fun_prop) measurable_const))

omit [Fintype ι] [DecidableEq ι] in
@[fun_prop] theorem measurable_empirical : Measurable (empirical : (ρ → ι → ℝ) → Matrix ι ι ℝ) := by
  apply Measurable.of_eval; intro i; apply Measurable.of_eval;intro j
  change Measurable (fun X=> (Fintype.card ρ : ℝ)⁻¹ * scatter X i j)
  simp_rw [scatter_entry];fun_prop

def varianceSum (T : Matrix ι ι ℝ) := ∑i,∑j,Var[fun x:ι → ℝ=>x i*x j;row T]

theorem varianceSum_nonneg (T : Matrix ι ι ℝ) : 0≤varianceSum T :=
  Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>variance_nonneg _ _

private theorem entry_chebyshev [Nonempty ρ] {T : Matrix ι ι ℝ} (hT : T.PosSemidef)
    (i j : ι) {ε : ℝ} (hε : 0<ε) :
    (rows ρ T).real {X | ε < |empirical X i j-T i j|} ≤ Var[fun x : ι→ℝ=>x i*x j;row T]/((Fintype.card ρ:ℝ)*ε^2) := by
  let d : ℝ := Fintype.card ρ
  have hd : 0<d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  let f (z : ι → ℝ) := z i*z j
  let μ := rows ρ T
  let X (r : ρ) (z : ρ → ι → ℝ) := f (z r)
  have mf : Measurable f := by dsimp [f];fun_prop
  have hv := memLp_product hT i j
  have mp (r : ρ) : MeasurePreserving (Function.eval r) μ (row T) := measurePreserving_eval _ _
  have hx r : MemLp (X r) 2 μ := hv.comp_measurePreserving (mp r)
  have hm r : ∫ z,X r z ∂μ = T i j := by
    have hh : ∫ z,X r z ∂μ=∫ z,f z ∂row T := by
      rw [← (mp r).map_eq,integral_map (mp r).measurable.aemeasurable mf.aestronglyMeasurable]
    exact hh.trans (mean_product hT i j)
  have hi : iIndepFun X μ := iIndepFun_pi (fun _=>mf.aemeasurable)
  have hvsum := IndepFun.variance_sum (s := Finset.univ) (X := X) (fun r _=>hx r)
    (fun r _ s _ hrs=>hi.indepFun hrs)
  have hvar (r : ρ) : Var[X r;μ] = Var[f;row T] := (mp r).variance_fun_comp mf.aemeasurable
  simp only [hvar,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hvsum
  have hp : MemLp (∑ r,X r) 2 μ := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (fun r _=>hx r)
  have hex : (∫ z, (∑ r,X r) z ∂μ)=d*T i j := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun r _=>(hx r).integrable (by norm_num))]
    simp only [hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,d]
  have hc := meas_ge_le_variance_div_sq hp (mul_pos hd hε)
  rw [hvsum,hex] at hc
  have hh : {z | ε < |empirical z i j-T i j|} ⊆ {z | d*ε ≤ |(∑ r,X r) z-d*T i j|} := by
    intro z hz
    change ε < |d⁻¹*scatter z i j-T i j| at hz
    have h1 := mul_le_mul_of_nonneg_left hz.le hd.le
    rw [← abs_of_pos hd,← abs_mul,abs_of_pos hd] at h1
    rw [mul_sub,mul_inv_cancel_left₀ hd.ne',scatter_entry] at h1
    simpa [X,f] using h1
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hh).trans hc)
  have hvn : 0≤Var[f;row T] := variance_nonneg _ _
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hvn) (sq_nonneg _))] at hr
  change (μ.real _)≤Var[f;row T]/(d*ε^2)
  exact hr.trans_eq (by change d*Var[f;row T]/(d*ε)^2=_;field_simp)

theorem box_failure [Nonempty ρ] {T : Matrix ι ι ℝ} (hT : T.PosSemidef) {ε : ℝ} (hε : 0<ε) :
    (rows ρ T).real (empirical ⁻¹' (box T ε)ᶜ) ≤ varianceSum T/((Fintype.card ρ:ℝ)*ε^2) := by
  let f (p : ι × ι) := {X : ρ→ι→ℝ | ε < |empirical X p.1 p.2 - T p.1 p.2|}
  have he : empirical ⁻¹' (box T ε)ᶜ ⊆ ⋃p, f p := by
    intro X hx
    change ¬∀ i j, |empirical X i j-T i j|≤ε at hx
    push Not at hx
    obtain ⟨i,j,h⟩:=hx
    exact mem_iUnion.mpr ⟨(i,j),h⟩
  apply (measureReal_mono he).trans
  apply (measureReal_iUnion_fintype_le f).trans
  calc
    _ ≤ ∑p : ι×ι, Var[fun z : ι→ℝ=>z p.1*z p.2;row T]/((Fintype.card ρ:ℝ)*ε^2) :=
      Finset.sum_le_sum (fun p _=>entry_chebyshev (ρ := ρ) hT p.1 p.2 hε)
    _ = _ := by rw [← Finset.sum_div,Fintype.sum_prod_type];rfl

end
end ConfidenceBalls.MultiGaussian
