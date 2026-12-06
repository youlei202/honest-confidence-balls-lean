module

public import ConfidenceBalls.MultiGaussianFaceOriginal
public import ConfidenceBalls.TraceCovariance
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Exact conditional simulation of discarded Gaussian studies. A fresh
Gaussian noise matrix and the retained observations reproduce the full
experiment at one allowed nuisance mean for each retained state. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian TraceCovariance
open scoped ENNReal Matrix Topology

noncomputable section

section Tensor

variable {σ α β : Type*} [Fintype σ] [MeasurableSpace α] [MeasurableSpace β]

/-- Pairing the corresponding coordinates of two independent product
samples gives the product of the pair laws, including heterogeneous rows. -/
theorem pair_rows (μ : σ→Measure α) (ν : σ→Measure β)
    [∀r,IsProbabilityMeasure (μ r)] [∀r,IsProbabilityMeasure (ν r)] :
    MeasurePreserving (fun z : (σ→α) × (σ→β)=>fun r=>(z.1 r,z.2 r))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun r=>(μ r).prod (ν r)) := by
  let f (z : (σ→α) × (σ→β)) (r : σ):=(z.1 r,z.2 r)
  have mf : Measurable f := by unfold f;fun_prop
  refine ⟨mf,?_⟩
  symm
  apply Measure.pi_eq
  intro t ht
  change (((Measure.pi μ).prod (Measure.pi ν)).map f) (univ.pi t)=_
  rw [Measure.map_apply mf (MeasurableSet.univ_pi ht),Measure.prod_apply (mf (MeasurableSet.univ_pi ht))]
  let q (r : σ) (x : α):=ν r (Prod.mk x ⁻¹' t r)
  have hq (r : σ) : Measurable (q r) := measurable_measure_prodMk_left (ht r)
  have hp (x : σ→α) : Prod.mk x ⁻¹' (f ⁻¹' univ.pi t)=univ.pi (fun r=>Prod.mk (x r) ⁻¹' t r) := by
    ext z;simp [f,Set.mem_pi]
  simp_rw [hp,Measure.pi_pi]
  change (∫⁻x : σ→α,∏r,q r (x r) ∂Measure.pi μ)=_
  have hi:=iIndepFun_pi (μ := μ) (X := q) (fun r=>(hq r).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi (fun r=>(hq r).comp (measurable_pi_apply r))]
  apply Finset.prod_congr rfl
  intro r _
  have hx:=measurePreserving_eval μ r
  change (∫⁻x, q r (x r) ∂Measure.pi μ)=(μ r).prod (ν r) (t r)
  rw [← lintegral_map (hq r) hx.measurable,hx.map_eq,Measure.prod_apply (ht r)]

end Tensor

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq κ] [DecidableEq σ]

private theorem raw_pair {C : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (m : ι→ℝ) (b : κ→ℝ) :
    MeasurePreserving (fun z : (ι→ℝ) × (κ→ℝ)=>Sum.elim z.1 z.2)
      ((observedRow m C).prod (observedRow b D)) (observedRow (Sum.elim m b) (fromBlocks C 0 0 D)) := by
  have hm : MeasurePreserving (@WithLp.toLp 2 (ι→ℝ)) (observedRow m C) (multivariateGaussian (WithLp.toLp 2 m) C) := by
    refine ⟨by fun_prop,?_⟩
    rw [observedRow,Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hb : MeasurePreserving (@WithLp.toLp 2 (κ→ℝ)) (observedRow b D) (multivariateGaussian (WithLp.toLp 2 b) D) := by
    refine ⟨by fun_prop,?_⟩
    rw [observedRow,Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hh:=(independent_coordinates hC hD (WithLp.toLp 2 m) (WithLp.toLp 2 b)).comp (hm.prod hb)
  exact (show MeasurePreserving WithLp.ofLp _ (observedRow (Sum.elim m b) (fromBlocks C 0 0 D))
    from ⟨by fun_prop,rfl⟩).comp hh

omit [DecidableEq σ] in
/-- Linear combinations of two independent Gaussian row samples, as a
measure-preserving map for the entire observation rather than a moment identity. -/
theorem mixed_rows {C : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (A : Matrix κ ι ℝ) (B : Matrix κ κ ℝ) (M : σ→ι→ℝ) :
    MeasurePreserving (fun z : (σ→ι→ℝ) × (σ→κ→ℝ)=>color A z.1+color B z.2)
      ((observed C M).prod (observed D 0)) (observed (A*C*Aᵀ+B*D*Bᵀ) (color A M)) := by
  let S:=fromBlocks C (0:Matrix ι κ ℝ) 0 D
  let m (r : σ):=Sum.elim (M r) (0:κ→ℝ)
  let W:=fromCols A B
  have he : W*S*Wᵀ=A*C*Aᵀ+B*D*Bᵀ := by simp [S,W,fromCols_mul_fromBlocks,transpose_fromCols,fromCols_mul_fromRows]
  have hb : color W m=color A M := by funext r;simp [color,m,W]
  let g (x : (σ→ι→ℝ) × (σ→κ→ℝ)) (r : σ):=Sum.elim (x.1 r) (x.2 r)
  have hg : MeasurePreserving g ((observed C M).prod (observed D 0)) (observed S m) :=
    (measurePreserving_pi _ _ (fun r=>raw_pair hC hD (M r) 0)).comp
      (pair_rows (fun r=>observedRow (M r) C) (fun _=>observedRow 0 D))
  have hl:=linear_observed W (diag_psd hC hD) m
  rw [he,hb] at hl
  have hh:=hl.comp hg
  convert hh using 1
  funext z r
  change A*ᵥz.1 r+B*ᵥz.2 r=fromCols A B*ᵥSum.elim (z.1 r) (z.2 r)
  rw [fromCols_mulVec_sumElim]

end
end ConfidenceBalls.MultiFace
