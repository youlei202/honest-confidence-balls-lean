module

public import ConfidenceBalls.GaussianFactorLimits
public import ConfidenceBalls.MultiGaussianContrasts
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! Normalizing the random orientation puts a deterministic mean on its
exact Gram orbit. The normalization is continuous near the identity on the
positive semidefinite cone, also when the prescribed bias Gram is singular. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology MatrixOrder

noncomputable section

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq ι] [DecidableEq κ]

def orbitFactor (H : Matrix κ κ ℝ) (M : Matrix κ ι ℝ) := (CFC.sqrt H)⁻¹*M

omit [Fintype ι] [DecidableEq ι] in
theorem orbitFactor_one (M : Matrix κ ι ℝ) : orbitFactor 1 M=M := by
  simp [orbitFactor,CFC.sqrt_one]

omit [Fintype ι] [DecidableEq ι] in
theorem normalized_color_gram (Z : ρ → κ → ℝ) (M : Matrix κ ι ℝ)
    (hH : (empirical Z).PosDef) :
    empirical (color (orbitFactor (empirical Z) M)ᵀ Z)=Mᵀ*M := by
  let H := empirical Z
  let A := CFC.sqrt H
  have hh : A*A=H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hu : IsUnit A.det := by
    have h := hH.det_pos.ne'
    change H.det≠0 at h
    rw [← hh,Matrix.det_mul] at h
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul h)
  have ht : Aᵀ=A := (CFC.sqrt_nonneg H).isSelfAdjoint.isHermitian.isSymm.eq
  rw [empirical_contrast,transpose_transpose]
  change (A⁻¹*M)ᵀ * H * (A⁻¹*M)=Mᵀ*M
  rw [transpose_mul,transpose_nonsing_inv,ht,← hh]
  simp only [Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ hu,
    Matrix.mul_nonsing_inv_cancel_left _ _ hu]

open scoped Matrix.Norms.L2Operator in
omit [Fintype ι] [DecidableEq ι] in
theorem orbitFactor_tendsto {α : Type*} {l : Filter α} {H : α → Matrix κ κ ℝ}
    {M : α → Matrix κ ι ℝ} {M₀ : Matrix κ ι ℝ}
    (hH : Tendsto H l (𝓝 1)) (hpos : ∀ᶠ z in l,(H z).PosSemidef)
    (hM : Tendsto M l (𝓝 M₀)) :
    Tendsto (fun z => orbitFactor (H z) (M z)) l (𝓝 M₀) := by
  have ht : Tendsto H l (𝓝[{x : Matrix κ κ ℝ | 0 ≤ x}] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hH,hpos.mono fun _ hx => hx.nonneg⟩
  have hs := (CFC.continuousOn_sqrt (A := Matrix κ κ ℝ) (x := 1) Matrix.PosSemidef.one.nonneg).tendsto.comp ht
  simp only [CFC.sqrt_one,Function.comp_def] at hs
  have hi := continuousAt_matrix_inv (1 : Matrix κ κ ℝ) (by
    simp only [Matrix.det_one,Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero)
  have hc : Continuous (fun z : Matrix κ κ ℝ × Matrix κ ι ℝ => z.1*z.2) := continuous_fst.matrix_mul continuous_snd
  have h := hc.continuousAt.tendsto.comp ((hi.tendsto.comp hs).prodMk_nhds hM)
  simpa [Function.comp_def,orbitFactor] using h

end
end ConfidenceBalls.MultiGaussian
