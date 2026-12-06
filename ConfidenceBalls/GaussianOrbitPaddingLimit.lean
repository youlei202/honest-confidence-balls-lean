module

public import ConfidenceBalls.GaussianOrbitRows

/-! Exact statistical padding in confidence units, with the original
dimension reduced by the fixed number of diagnostic columns. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem units_orbit (L : ℝ) (hL : 0<L) (B : Matrix ι ι ℝ) :
    (Prod.snd ⁻¹' physicalOrbit σ L B : Set (State σ ι))=OrbitPadding.orbit σ (L•B) := by
  ext s
  change L⁻¹•scatter s.2=B ↔ Studies.diagGram (Matrix.of s.2)=L•B
  have he : scatter s.2=Studies.diagGram (Matrix.of s.2):=scatter_matrix s.2
  rw [← he]
  exact ⟨fun h=>by rw [← h,smul_smul,mul_inv_cancel₀ hL.ne',one_smul],
    fun h=>by rw [h,smul_smul,inv_mul_cancel₀ hL.ne',one_smul]⟩

theorem actual_padding (d : ℕ) {L : ℝ} (hL : 0<L) (G : Full ι) {B C : Matrix ι ι ℝ}
    (hi : (C-B).PosSemidef) (hd : Fintype.card ι≤d) :
    configurationRadius (d-Fintype.card ι) L G B≤configurationRadius d L G C := by
  let row:=byRow G
  let _ (θ : ℝ) (b : ι→ℝ) : IsProbabilityMeasure (row θ b):=inferInstanceAs (IsProbabilityMeasure (byRow G θ b))
  let δ:=SingleLower.ee (-L)
  let m:=d-Fintype.card ι
  have hcard : Fintype.card (Fin m⊕ι)=Fintype.card (Fin d):=by simp only [Fintype.card_sum,Fintype.card_fin];dsimp only [m];omega
  let e:=Fintype.equivOfCardEq hcard
  have hh:=OrbitPadding.radius_psd (ι := Fin m) row (L•B) (L•(C-B)) (hi.smul hL.le) δ
  have he : L•B+L•(C-B)=L•C:=by rw [← smul_add,add_sub_cancel]
  rw [he,row_radius_equal e row (L•C) δ] at hh
  unfold configurationRadius
  rw [units_orbit _ hL,units_orbit _ hL]
  exact hh

end
end ConfidenceBalls.MultiFace
