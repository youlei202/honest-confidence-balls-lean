module

public import ConfidenceBalls.GaussianOrbitReference
public import ConfidenceBalls.GaussianFaceProjection

/-! A common-law test converse for a reliability face. A positive
definite reference Gram is attainable at the joint variational cost,
including when its noncentral increment is rank deficient. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology MatrixOrder

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem face_reference (d : ℕ → ℕ) [∀ n, NeZero (d n)] (hd : Tendsto (fun n => (d n:ℝ)) atTop atTop)
    {G T S : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) (hST : (S-T).PosSemidef)
    (A : Matrix κ ι ℝ) (hH : (A*G*Aᵀ).PosDef) {a : ℝ}
    (hcost : divergence G T+((A*G*Aᵀ)⁻¹*(A*(S-T)*Aᵀ)).trace/2<a)
    (f : (n : ℕ) → (Fin (d n) → ι → ℝ) → ℝ≥0∞) (hf : ∀ n,Measurable (f n))
    (h1 : ∀ n X,f n X≤1) (C : ℝ≥0∞) (hC : C≠⊤)
    (hsmall : ∀ᶠ n in atTop, ∀ m : Matrix (Fin (d n)) ι ℝ, m*Aᵀ=0 →
      (∫⁻X,f n X ∂observed G m)≤C*SingleLower.ee (-a*(d n:ℝ))) :
    Tendsto (fun n => ∫⁻X,f n X ∂rows (Fin (d n)) S) atTop (𝓝 0) := by
  let Y := CFC.sqrt (S-T)
  let Q := Y*Aᵀ
  let M := Y-faceCorrection G A Q
  have hsym : Yᵀ=Y := (CFC.sqrt_nonneg (S-T)).isSelfAdjoint.isHermitian.isSymm.eq
  have hY : Yᵀ*Y=S-T := by rw [hsym];exact CFC.sqrt_mul_sqrt_self _ hST.nonneg
  have hQ : Qᵀ*Q=A*(S-T)*Aᵀ := by
    change (Y*Aᵀ)ᵀ*(Y*Aᵀ)=_
    rw [transpose_mul,transpose_transpose,← hY]
    simp only [Matrix.mul_assoc]
  have hM : M*Aᵀ=0 := by
    dsimp only [M]
    rw [Matrix.sub_mul,faceCorrection_contrast G A hH Q]
    exact sub_self _
  have hc : divergence G T+factorTrace G (Y-M) 1/2<a := by
    rw [show Y-M=faceCorrection G A Q by dsimp [M];abel,faceCorrection_cost hG A hH Q,hQ]
    exact hcost
  have hh := orbit_reference d hd hG hT Y M (fun _ => M) tendsto_const_nhds hc f hf h1 C hC (by
    filter_upwards [hsmall] with n hn
    intro m hm
    exact hn m (empirical_eq_forces_contrast A m M hM hm))
  rwa [hY,sub_add_cancel] at hh

end
end ConfidenceBalls.MultiGaussian
