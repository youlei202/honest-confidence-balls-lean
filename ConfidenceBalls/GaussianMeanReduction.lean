module

public import ConfidenceBalls.MultiGaussianFaceDiscard

/-! Exact reduction of a Gaussian mean constrained to a known linear
subspace. Generalized least squares gives the reduced observation.
Independent parameter-free noise reconstructs the original experiment. -/

@[expose] public section

namespace ConfidenceBalls.GaussianMeanReduction

open Matrix MeasureTheory ProbabilityTheory MultiGaussian MultiFace TraceGaussian

noncomputable section

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq κ]

def precision (G : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) := Aᵀ*G⁻¹*A
def covariance (G : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) := (precision G A)⁻¹
def readout (G : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) := covariance G A*Aᵀ*G⁻¹
def remainder (G : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) := 1-A*readout G A

theorem readout_left {G : Matrix ι ι ℝ} {A : Matrix ι κ ℝ} (h : (precision G A).PosDef) :
    readout G A*A=1 := by
  calc
    _=(precision G A)⁻¹*precision G A:=by simp only [readout,covariance,precision,Matrix.mul_assoc]
    _=_:=Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')

theorem readout_cov {G : Matrix ι ι ℝ} (hG : G.PosDef) (A : Matrix ι κ ℝ) :
    readout G A*G=covariance G A*Aᵀ := by
  rw [readout,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),Matrix.mul_one]

theorem reduced_covariance {G : Matrix ι ι ℝ} (hG : G.PosDef) {A : Matrix ι κ ℝ}
    (h : (precision G A).PosDef) : readout G A*G*(readout G A)ᵀ=covariance G A := by
  rw [readout_cov hG,Matrix.mul_assoc,← Matrix.transpose_mul,readout_left h,transpose_one,Matrix.mul_one]

theorem covariance_split {G : Matrix ι ι ℝ} (hG : G.PosDef) {A : Matrix ι κ ℝ}
    (h : (precision G A).PosDef) :
    A*covariance G A*Aᵀ+remainder G A*G*(remainder G A)ᵀ=G := by
  let L:=readout G A
  let C:=covariance G A
  let R:=remainder G A
  have hc : C.PosDef:=h.inv
  have hl : L*G=C*Aᵀ:=readout_cov hG A
  have ht : G*Lᵀ=A*C:=by simpa only [transpose_mul,transpose_transpose,hG.isHermitian.isSymm.eq,hc.isHermitian.isSymm.eq] using congrArg Matrix.transpose hl
  have hr : R*G=G-A*(L*G):=by change (1-A*L)*G=_;rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  have hz : R*G*Lᵀ=0:=by
    rw [hr,Matrix.sub_mul,Matrix.mul_assoc,ht]
    change A*C-A*(readout G A*G*(readout G A)ᵀ)=0
    rw [reduced_covariance hG h,sub_self]
  have hd : R*G*Rᵀ=R*G:=by
    change R*G*(1-A*L)ᵀ=_
    rw [transpose_sub,transpose_one,transpose_mul,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hz,Matrix.zero_mul,sub_zero]
  change A*C*Aᵀ+R*G*Rᵀ=G
  rw [hd,hr,hl,Matrix.mul_assoc];abel

omit [DecidableEq κ] [DecidableEq ι] [Fintype ι] [Fintype σ] in
theorem color_product (A : Matrix ι κ ℝ) {γ : Type*} [Fintype γ] (D : Matrix κ γ ℝ) (m : σ→γ→ℝ) :
    color A (color D m)=color (A*D) m := by funext r;simp only [color,Matrix.mulVec_mulVec]

theorem extract_law {G : Matrix ι ι ℝ} (hG : G.PosDef) {A : Matrix ι κ ℝ}
    (h : (precision G A).PosDef) (m : σ→κ→ℝ) :
    MeasurePreserving (color (readout G A)) (observed G (color A m)) (observed (covariance G A) m) := by
  have hh:=linear_observed (readout G A) hG.posSemidef (color A m)
  rwa [reduced_covariance hG h,color_product,readout_left h,show color (1 : Matrix κ κ ℝ) m=m from
    funext fun r=>Matrix.one_mulVec _] at hh

def simulator (G : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) : Kernel (σ→κ→ℝ) (σ→ι→ℝ) :=
  Kernel.deterministic (fun z : (σ→κ→ℝ) × (σ→ι→ℝ)=>color A z.1+color (remainder G A) z.2)
      (by have hw:=measurable_color (σ := σ) A;have hz:=measurable_color (σ := σ) (remainder G A);fun_prop) ∘ₖ
    (Kernel.id ×ₖ Kernel.const (σ→κ→ℝ) (observed G (0:σ→ι→ℝ)))

instance (G : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) : IsMarkovKernel (simulator (σ:=σ) G A) := by
  unfold simulator;infer_instance

theorem simulate_law {G : Matrix ι ι ℝ} (hG : G.PosDef) {A : Matrix ι κ ℝ}
    (h : (precision G A).PosDef) (m : σ→κ→ℝ) :
    simulator G A ∘ₘ observed (covariance G A) m=observed G (color A m) := by
  rw [simulator,← Measure.comp_assoc,Measure.deterministic_comp_eq_map,← Measure.compProd_eq_comp_prod,Measure.compProd_const]
  have hc : (covariance G A).PosSemidef:=h.inv.posSemidef
  have hh:=mixed_rows hc hG.posSemidef A (remainder G A) m
  rw [covariance_split hG h] at hh
  exact hh.map_eq

end
end ConfidenceBalls.GaussianMeanReduction
