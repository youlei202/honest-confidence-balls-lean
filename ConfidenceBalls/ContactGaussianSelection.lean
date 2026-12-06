module

public import ConfidenceBalls.ContactGaussianStudies

/-! The two Gaussian contact votes select a single report from the original
study data. The same rule controls the joint event on both faces. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η ρ : Type*} [Fintype ι] [Fintype η] [Fintype ρ] [DecidableEq ι] [DecidableEq η] [DecidableEq ρ]

/-- Every linear normal on the symmetric diagnostic cone has a symmetric
trace representative. -/
theorem symmetric_normal (ℓ : Matrix ι ι ℝ →ₗ[ℝ] ℝ) :
    ∃ A : Matrix ι ι ℝ, A.IsSymm ∧ ∀ H : Matrix ι ι ℝ,H.PosDef→ℓ H=(A*H).trace := by
  let B:=Matrix.of fun i j=>ℓ (Matrix.single j i 1)
  have he (H : Matrix ι ι ℝ) : ℓ H=(B*H).trace := by
    conv_lhs=>rw [matrix_eq_sum_single H]
    simp only [map_sum]
    change _=∑i,∑j,ℓ (Matrix.single j i 1)*H j i
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    have hs : single j i (H j i)=H j i • (single j i 1 : Matrix ι ι ℝ) := by simp [Matrix.smul_single]
    rw [hs,ℓ.map_smul,smul_eq_mul,mul_comm]
  refine ⟨(1/2:ℝ) • (B+Bᵀ),(isSymm_add_transpose_self B).smul _,?_⟩
  intro H hH
  have ht : (Bᵀ*H).trace=(B*H).trace := by
    conv_lhs=>rw [← hH.isHermitian.isSymm.eq]
    exact trace_transpose_mul B H
  rw [he,Matrix.smul_mul,trace_smul,Matrix.add_mul,trace_add,ht,smul_eq_mul];ring

/-- Both tests depend on design, sample size, confidence and data alone. -/
def studySelection {Θ : Type*} (N L h k : ℝ) (A B : Matrix ι ι ℝ)
    (base one two : MultiFace.Data ρ ι→Report Θ) (x : MultiFace.Data ρ ι) :=
  selectTwo (base x) (one x) (two x) (lowerVote (L*h) (studyScore N A x)) (lowerVote (L*k) (studyScore N B x))

def jointError {X Θ : Type*} [MeasurableSpace X] (μ : Measure X) (θ : Θ) (r : ℝ) (out : X→Report Θ) :=
  μ.real {x | θ∉(out x).region ∨ r<(out x).radius}

local instance {Γ : MultiFace.Full ι} (s : MultiFace.State ρ ι) : IsProbabilityMeasure (MultiFace.original Γ s) :=
  inferInstanceAs (IsProbabilityMeasure (observed Γ (MultiFace.rawMean s.1 s.2)))

theorem gaussian_selection {Γ : MultiFace.Full ι} {e f : ι→ℝ} {τ : ℝ}
    (c : SupportingContact {H : Matrix ι ι ℝ | H.PosDef}
      (fun p=>rankRate η τ (studyCov Γ) e p.2 p.1) (freeRate η τ (studyCov Γ) f))
    (v : SupportingContact {H : Matrix ι ι ℝ | H.PosDef}
      (fun p=>rankRate η τ (studyCov Γ) f p.2 p.1) (freeRate η τ (studyCov Γ) e))
    (a : η) (hτ : 0<τ) (hΓ : Γ.PosDef) :
    ∃ A B : Matrix ι ι ℝ, A.IsSymm ∧ B.IsSymm ∧ ∀ D E₀ : ℝ,
    ∃ C>0, ∃ L₀>0, ∀ L≥L₀, ∀ d : ℕ, |(d:ℝ)-τ*L|≤D → ∀ N>0, ∀ θ : E (Fin d),
    ∀ (u : Fin d→ℝ) (r : ℝ) (base one two : MultiFace.Data (Fin d) ι→Report (E (Fin d))),
    let out:=studySelection N L (c.score c.point) (v.score v.point) A B base one two
    let P:=MultiFace.original (N⁻¹ • Γ) (θ,rankMeans u e)
    let Q:=MultiFace.original (N⁻¹ • Γ) (θ,rankMeans u f)
    (L*c.bias-N*GaussianNorm.normSq u≤E₀ → jointError P θ r out≤
      P.real {x | θ∉(base x).region}+jointError P θ r one+C/√L*exp (-L)) ∧
    (L*v.bias-N*GaussianNorm.normSq u≤E₀ → jointError Q θ r out≤
      Q.real {x | θ∉(base x).region}+jointError Q θ r two+C/√L*exp (-L)) := by
  obtain ⟨A,hA,hsc⟩:=symmetric_normal c.score
  obtain ⟨B,hB,hsv⟩:=symmetric_normal v.score
  refine ⟨A,B,hA,hB,?_⟩
  intro D E₀
  obtain ⟨C,hC,W,hW,h1⟩:=study_contact_errors c a hτ hΓ hA hsc D E₀
  obtain ⟨K,hK,Z,hZ,h2⟩:=study_contact_errors v a hτ hΓ hB hsv D E₀
  refine ⟨C+K,add_pos hC hK,max W Z,lt_of_lt_of_le hW (le_max_left _ _),?_⟩
  intro L hL d hd N hN θ u r base one two
  obtain ⟨hp,hq⟩:=h1 L ((le_max_left _ _).trans hL) d hd N hN θ
  obtain ⟨hz,hw⟩:=h2 L ((le_max_right _ _).trans hL) d hd N hN θ
  let P:=MultiFace.original (N⁻¹ • Γ) (θ,rankMeans u e)
  let Q:=MultiFace.original (N⁻¹ • Γ) (θ,rankMeans u f)
  let p:=selectTwoJointErrors P θ r base one two (studyScore N A) (studyScore N B)
    (measurable_studyScore ..) (measurable_studyScore ..) (L*c.score c.point) (L*v.score v.point)
  let q:=selectTwoJointErrors Q θ r base one two (studyScore N A) (studyScore N B)
    (measurable_studyScore ..) (measurable_studyScore ..) (L*c.score c.point) (L*v.score v.point)
  constructor
  · intro hu
    apply p.1.trans
    have h₁:=hp u hu
    have h₂:=hw u
    change (P.map (studyScore N A)).real _≤_ at h₁
    change (P.map (studyScore N B)).real _≤_ at h₂
    dsimp only [jointError]
    change _+_+(P.map (studyScore N B)).real _+(P.map (studyScore N A)).real _≤_+_+_
    rw [add_div,add_mul];linarith
  · intro hu
    apply q.2.trans
    have h₁:=hz u hu
    have h₂:=hq u
    change (Q.map (studyScore N B)).real _≤_ at h₁
    change (Q.map (studyScore N A)).real _≤_ at h₂
    dsimp only [jointError]
    change _+_+(Q.map (studyScore N A)).real _+(Q.map (studyScore N B)).real _≤_+_+_
    rw [add_div,add_mul];linarith

end
end ConfidenceBalls.Contact
