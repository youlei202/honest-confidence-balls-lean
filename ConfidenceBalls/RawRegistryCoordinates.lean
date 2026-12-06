module

public import ConfidenceBalls.MultiGaussianFaceOriginal
public import ConfidenceBalls.RawOriginalRates

/-! The vector reference used by the iid comparison is exactly the law of
the three independent-coordinate Gaussian study means. The identification
uses only the covariance identity of the shape factor; it does not depend
on a chosen square root. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

def studyId : Option (Fin 2) ≃ Fin 3:=(finSuccEquiv 2).symm

def encode {d : ℕ} (X : Data (Fin d) (Fin 2)) : V (d*3) :=
  WithLp.toLp 2 (fun p=>X (finProdFinEquiv.symm p).1 (studyId.symm (finProdFinEquiv.symm p).2))

def decode {d : ℕ} (u : V (d*3)) : Data (Fin d) (Fin 2) :=
  fun k i=>u (finProdFinEquiv (k,studyId i))

theorem decode_encode {d : ℕ} (X : Data (Fin d) (Fin 2)) : decode (encode X)=X := by
  funext k i;change X (finProdFinEquiv.symm (finProdFinEquiv (k,studyId i))).1 (studyId.symm (finProdFinEquiv.symm (finProdFinEquiv (k,studyId i))).2)=_
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem encode_decode {d : ℕ} (x : V (d*3)) : encode (decode x)=x := by
  ext i
  change x (finProdFinEquiv ((finProdFinEquiv.symm i).1,studyId (studyId.symm (finProdFinEquiv.symm i).2)))=x i
  rw [Equiv.apply_symm_apply,Prod.mk.eta,Equiv.apply_symm_apply]

@[fun_prop] theorem measurable_encode {d : ℕ} : Measurable (@encode d) := by
  apply (MeasurableEquiv.toLp 2 (Fin (d*3)→ℝ)).measurable.comp
  fun_prop

@[fun_prop] theorem measurable_decode {d : ℕ} : Measurable (@decode d) := by unfold decode;fun_prop

def block {d : ℕ} (p : StudyDesign d) : Full (Fin 2) := p.covariance.submatrix studyId studyId

def meanVector {d : ℕ} (s : State (Fin d) (Fin 2)) := encode (rawMean s.1 s.2)

private theorem sum_coords {d : ℕ} (f : Fin d→Option (Fin 2)→ℝ) :
    (∑q : Fin (d*3), f (finProdFinEquiv.symm q).1 (studyId.symm (finProdFinEquiv.symm q).2))=
      ∑r,∑i,f r i := by
  rw [← finProdFinEquiv.sum_comp (fun q : Fin (d*3)=>f (finProdFinEquiv.symm q).1 (studyId.symm (finProdFinEquiv.symm q).2))]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _=>studyId.symm.sum_comp (f r)

theorem encoded_inner {d : ℕ} (X : Data (Fin d) (Fin 2)) (t : V (d*3)) :
    ⟪encode X,t⟫=∑k,⟪WithLp.toLp 2 (X k),WithLp.toLp 2 (decode t k)⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct]
  have hh:=sum_coords (fun r i=>decode t r i*X r i)
  change (∑p, t p*X (finProdFinEquiv.symm p).1 (studyId.symm (finProdFinEquiv.symm p).2))=_
  simpa only [decode,Equiv.apply_symm_apply,Prod.mk.eta] using hh

theorem encoded_quadratic {d : ℕ} (p : StudyDesign d) (t : V (d*3)) :
    (∑k,Gram.loss (block p) (decode t k))=‖p.factor.toContinuousLinearMap.adjoint t‖^2 := by
  rw [← real_inner_self_eq_norm_sq,p.replicated]
  unfold studyBilinear Gram.loss dotProduct Matrix.mulVec
  apply Finset.sum_congr rfl
  intro k _
  rw [← studyId.sum_comp (fun i=>∑j,studyCoord t k i*p.covariance i j*studyCoord t k j)]
  apply Finset.sum_congr rfl
  intro i _
  change decode t k i*(∑j,block p i j*decode t k j)=_
  rw [Finset.mul_sum,← studyId.sum_comp (fun j=>studyCoord t k (studyId i)*p.covariance (studyId i) j*studyCoord t k j)]
  apply Finset.sum_congr rfl
  intro j _
  change t (finProdFinEquiv (k,studyId i))*(p.covariance (studyId i) (studyId j)*t (finProdFinEquiv (k,studyId j)))=_
  rw [← mul_assoc];rfl

theorem observed_char {d : ℕ} {G : Full (Fin 2)} (hG : G.PosSemidef) (M : Data (Fin d) (Fin 2)) (t : V (d*3)) :
    charFun ((observed G M).map encode) t=
      Complex.exp ((⟪encode M,t⟫:ℝ)*Complex.I-(∑k,Gram.loss G (decode t k):ℝ)/2) := by
  rw [charFun_apply,integral_map measurable_encode.aemeasurable (by fun_prop)]
  have he (X : Data (Fin d) (Fin 2)) :
      Complex.exp ((⟪encode X,t⟫:ℝ)*Complex.I)=∏k,Complex.exp ((⟪WithLp.toLp 2 (X k),WithLp.toLp 2 (decode t k)⟫:ℝ)*Complex.I):=by
    rw [encoded_inner,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  simp_rw [he]
  rw [observed,integral_fintype_prod_eq_prod (f:=fun k (x : Option (Fin 2)→ℝ)=>Complex.exp ((⟪WithLp.toLp 2 x,WithLp.toLp 2 (decode t k)⟫:ℝ)*Complex.I))]
  have hrow (k : Fin d) : (∫x,Complex.exp ((⟪WithLp.toLp 2 x,WithLp.toLp 2 (decode t k)⟫:ℝ)*Complex.I) ∂observedRow (M k) G)=
      Complex.exp ((⟪WithLp.toLp 2 (M k),WithLp.toLp 2 (decode t k)⟫:ℝ)*Complex.I-(Gram.loss G (decode t k):ℝ)/2) := by
    rw [observedRow,integral_map (by fun_prop) (by fun_prop)]
    change charFun (multivariateGaussian (WithLp.toLp 2 (M k)) G) (WithLp.toLp 2 (decode t k))=_
    rw [charFun_multivariateGaussian hG,real_inner_comm]
    rfl
  rw [Finset.prod_congr rfl (fun k _=>hrow k),← Complex.exp_sum]
  congr 1
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_div,encoded_inner,Complex.ofReal_sum,Complex.ofReal_sum]

theorem physical_char {d : ℕ} (m : V d) (A : V d→L[ℝ] V d) {n : ℕ} (hn : 0<n) (t : V d) :
    charFun (physicalReference m A n) t=
      Complex.exp ((⟪m,t⟫:ℝ)*Complex.I-(((n:ℝ)⁻¹*‖A.adjoint t‖^2:ℝ):ℂ)/2) := by
  let c:=(1:ℝ)/√(n:ℝ)
  let g (x : V d):=c•A x
  have he : physicalReference m A n=((stdGaussian (V d)).map g).map (m+·):=by
    rw [Measure.map_map (by fun_prop) (show Measurable g by dsimp only [g];fun_prop)];rfl
  rw [he,charFun_map_const_add]
  have hg : charFun ((stdGaussian (V d)).map g) t=charFun (stdGaussian (V d)) (c•A.adjoint t):=by
    rw [charFun_apply,charFun_apply,integral_map (show Measurable g by dsimp only [g];fun_prop).aemeasurable (by fun_prop)]
    congr with x
    simp only [g,real_inner_smul_left,real_inner_smul_right,A.adjoint_inner_right]
  rw [hg,charFun_stdGaussian,← Complex.exp_add]
  have hc : 0<c:=one_div_pos.mpr (sqrt_pos.mpr (by exact_mod_cast hn))
  have hs : c^2=(n:ℝ)⁻¹:=by dsimp only [c];rw [div_pow,sq_sqrt (Nat.cast_nonneg n),one_pow,one_div]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  have hh : ((c*‖A.adjoint t‖:ℝ):ℂ)^2=(((n:ℝ)⁻¹*‖A.adjoint t‖^2:ℝ):ℂ):=by exact_mod_cast (mul_pow c ‖A.adjoint t‖ 2).trans (congrArg (·*‖A.adjoint t‖^2) hs)
  congr 1;linear_combination -(1/2:ℂ)*hh

theorem physical_reference {d n : ℕ} (hn : 0<n) (p : StudyDesign d) (hp : (block p).PosSemidef) (s : State (Fin d) (Fin 2)) :
    MeasurePreserving encode (original ((n:ℝ)⁻¹•block p) s) (physicalReference (meanVector s) p.factor.toContinuousLinearMap n) := by
  let _ : IsProbabilityMeasure (original ((n:ℝ)⁻¹•block p) s):=inferInstanceAs (IsProbabilityMeasure (observed ((n:ℝ)⁻¹•block p) (rawMean s.1 s.2)))
  let _ : IsProbabilityMeasure (physicalReference (meanVector s) p.factor.toContinuousLinearMap n):=(Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine ⟨measurable_encode,?_⟩
  apply Measure.ext_of_charFun
  funext t
  rw [original,observed_char (hp.smul (inv_nonneg.mpr (Nat.cast_nonneg n))),physical_char _ _ hn]
  have he (k : Fin d) : Gram.loss ((n:ℝ)⁻¹•block p) (decode t k)=(n:ℝ)⁻¹*Gram.loss (block p) (decode t k):=by
    simp only [Gram.loss,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  simp_rw [he]
  rw [← Finset.mul_sum,encoded_quadratic]
  rfl

theorem physical_decode {d n : ℕ} (hn : 0<n) (p : StudyDesign d) (hp : (block p).PosSemidef) (s : State (Fin d) (Fin 2)) :
    MeasurePreserving decode (physicalReference (meanVector s) p.factor.toContinuousLinearMap n) (original ((n:ℝ)⁻¹•block p) s) := by
  have h:=physical_reference hn p hp s
  refine ⟨measurable_decode,?_⟩
  rw [← h.map_eq,Measure.map_map measurable_decode measurable_encode,show decode ∘ encode=id from funext decode_encode,Measure.map_id]

end
end ConfidenceBalls.Raw.Registry
