module

public import ConfidenceBalls.RawRegistryExperiment

/-! Adding independent Gaussian row noise simulates a larger study
covariance without changing either mean or any bias shell. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

def addData {d : ℕ} (xy : Data (Fin d) (Fin 2)×Data (Fin d) (Fin 2)):=xy.1+xy.2

@[fun_prop] theorem measurable_addData {d : ℕ} : Measurable (@addData d) := by unfold addData;fun_prop

theorem encoded_add {d : ℕ} (x y : Data (Fin d) (Fin 2)) : encode (x+y)=encode x+encode y := rfl
theorem encoded_zero {d : ℕ} : encode (0:Data (Fin d) (Fin 2))=0 := rfl

theorem observed_sum {d : ℕ} {G D : Full (Fin 2)} (hG : G.PosSemidef) (hD : D.PosSemidef) (M : Data (Fin d) (Fin 2)) :
    MeasurePreserving addData ((observed G M).prod (observed D (0:Data (Fin d) (Fin 2)))) (observed (G+D) M) := by
  let μ:=observed G M
  let ν:=observed D (0:Data (Fin d) (Fin 2))
  have _ : IsProbabilityMeasure μ:=inferInstanceAs (IsProbabilityMeasure (observed _ _))
  have _ : IsProbabilityMeasure ν:=inferInstanceAs (IsProbabilityMeasure (observed _ _))
  have eq : (((μ.prod ν).map addData).map encode)=(observed (G+D) M).map encode:=by
    apply Measure.ext_of_charFun
    funext t
    have cp : charFun (((μ.prod ν).map addData).map encode) t=charFun (μ.map encode) t*charFun (ν.map encode) t := by
      rw [Measure.map_map measurable_encode measurable_addData,charFun_apply,integral_map (measurable_encode.comp measurable_addData).aemeasurable (by fun_prop)]
      have hp (m : Measure (Data (Fin d) (Fin 2))) : charFun (m.map encode) t=∫x,Complex.exp ((⟪encode x,t⟫:ℝ)*Complex.I) ∂m:=by rw [charFun_apply,integral_map measurable_encode.aemeasurable (by fun_prop)]
      rw [hp,hp,← integral_prod_mul]
      apply integral_congr_ae;filter_upwards with z
      simp only [Function.comp_apply,addData,encoded_add,inner_add_left,Complex.ofReal_add]
      rw [← Complex.exp_add];congr 1;ring
    change charFun (((μ.prod ν).map addData).map encode) t=_
    rw [cp,observed_char hG,observed_char hD,observed_char (hG.add hD),encoded_zero,inner_zero_left,Complex.ofReal_zero,zero_mul,zero_sub,← Complex.exp_add]
    have he (r : Fin d) : Gram.loss (G+D) (decode t r)=Gram.loss G (decode t r)+Gram.loss D (decode t r):=by simp only [Gram.loss,Matrix.add_mulVec,dotProduct_add]
    simp_rw [he]
    rw [Finset.sum_add_distrib,Complex.ofReal_add];congr 1;ring
  refine ⟨measurable_addData,?_⟩
  have hh:=congrArg (Measure.map decode) eq
  rwa [Measure.map_map measurable_decode measurable_encode,Measure.map_map measurable_decode measurable_encode,
    show decode ∘ encode=id from funext decode_encode,Measure.map_id,Measure.map_id] at hh

def inflate {d : ℕ} (D : Full (Fin 2)) : Kernel (Data (Fin d) (Fin 2)) (Data (Fin d) (Fin 2)) :=
  (Kernel.id ×ₖ Kernel.const _ (observed D (0:Data (Fin d) (Fin 2)))).map addData

instance {d : ℕ} (D : Full (Fin 2)) : IsMarkovKernel (inflate (d:=d) D) :=
  Kernel.IsMarkovKernel.map _ measurable_addData

theorem inflate_law {d : ℕ} {G D : Full (Fin 2)} (hG : G.PosSemidef) (hD : D.PosSemidef) (s : State (Fin d) (Fin 2)) :
    inflate D ∘ₘ original G s=original (G+D) s := by
  have _ : IsProbabilityMeasure (original G s):=inferInstanceAs (IsProbabilityMeasure (observed G (rawMean s.1 s.2)))
  rw [inflate,← Measure.map_comp _ _ measurable_addData,← Measure.compProd_eq_comp_prod,Measure.compProd_const]
  exact (observed_sum hG hD (rawMean s.1 s.2)).map_eq

theorem inflation_valid {d : ℕ} {G S : Full (Fin 2)} (hG : G.PosSemidef) (hD : (S-G).PosSemidef)
    (K : Experiment.Rule (Data (Fin d) (Fin 2)) (V d)) (A : Set (State (Fin d) (Fin 2))) (r δ : ℝ≥0∞)
    (h : Experiment.valid (original S) Prod.fst K A r δ) :
    Experiment.valid (original G) Prod.fst (K ∘ₖ inflate (S-G)) A r δ := by
  intro t ht
  change ((K ∘ₖ inflate _) ∘ₘ original G t) _≤_
  rw [← Measure.comp_assoc,inflate_law hG hD,add_sub_cancel]
  exact h t ht

theorem inflation_radius {d : ℕ} {G S : Full (Fin 2)} (hG : G.PosSemidef) (hD : (S-G).PosSemidef)
    (A H : Set (State (Fin d) (Fin 2))) (δ : ℝ≥0∞) :
    Experiment.radius (original G) Prod.fst A H δ≤Experiment.radius (original S) Prod.fst A H δ := by
  apply sInf_le_sInf
  rintro r ⟨K,hK,hA,hH⟩
  exact ⟨K ∘ₖ inflate (S-G),inferInstance,inflation_valid hG hD K A _ _ hA,inflation_valid hG hD K H _ _ hH⟩

end
end ConfidenceBalls.Raw.Registry
