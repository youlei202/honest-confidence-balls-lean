module

public import ConfidenceBalls.ContactGaussianEquality
public import ConfidenceBalls.MultiGaussianFaceOriginal

/-! The contact votes as statistics of the original studies, with common
unknown target and covariance divided by the precision. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η ρ : Type*} [Fintype ι] [Fintype η] [Fintype ρ] [DecidableEq ι] [DecidableEq η] [DecidableEq ρ]

def studyContrast (ι : Type*) [DecidableEq ι] : Matrix ι (Option ι) ℝ :=
  (MultiFace.delta ι).submatrix some id

def studyCov (Γ : MultiFace.Full ι) := studyContrast ι*Γ*(studyContrast ι)ᵀ

def studyScore (N : ℝ) (A : Matrix ι ι ℝ) (X : MultiFace.Data ρ ι) :=
  rawScore A (color (√N • studyContrast ι) X)

omit [DecidableEq ρ] in
@[fun_prop] theorem measurable_studyScore (N : ℝ) (A : Matrix ι ι ℝ) :
    Measurable (studyScore (ρ := ρ) N A) :=
  (measurable_rawScore A).comp (MultiFace.measurable_color _)

theorem studyCov_posDef {Γ : MultiFace.Full ι} (hΓ : Γ.PosDef) : (studyCov Γ).PosDef :=
  (congruence_posDef hΓ MultiFace.delta_injective).submatrix (Option.some_injective ι)

theorem studyContrast_action (x : Option ι→ℝ) (i : ι) :
    ((studyContrast ι)*ᵥ x) i=x (some i)-x none :=
  congrFun (MultiFace.delta_action x) (some i)

omit [DecidableEq ρ] in
theorem study_score_law {Γ : MultiFace.Full ι} (hΓ : Γ.PosSemidef) {N : ℝ} (hN : 0<N)
    (A : Matrix ι ι ℝ) (θ : E ρ) (u : ρ→ℝ) (e : ι→ℝ) :
    (MultiFace.original (N⁻¹ • Γ) (θ,rankMeans u e)).map (studyScore N A)=
    scoreLaw (studyCov Γ) A (rankMeans (√N • u) e) := by
  let D:=studyContrast ι
  have hh:=MultiFace.linear_observed (√N • D) (hΓ.smul (inv_nonneg.mpr hN.le))
    (MultiFace.rawMean θ (rankMeans u e))
  have hg : (√N • D)*(N⁻¹ • Γ)*(√N • D)ᵀ=studyCov Γ := by
    simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    change _ • (D*Γ*Dᵀ)=D*Γ*Dᵀ
    apply (congrArg (fun z : ℝ=>z • (D*Γ*Dᵀ)) _).trans (one_smul _ _)
    field_simp;linear_combination sq_sqrt hN.le
  have hm : color (√N • D) (MultiFace.rawMean θ (rankMeans u e))=rankMeans (√N • u) e := by
    funext r i
    change ((√N • D)*ᵥ MultiFace.rawMean θ (rankMeans u e) r) i=_
    rw [Matrix.smul_mulVec]
    change √N*((D*ᵥ MultiFace.rawMean θ (rankMeans u e) r) i)=_
    rw [studyContrast_action]
    simp [MultiFace.rawMean,rankMeans];ring
  rw [hg,hm] at hh
  rw [scoreLaw,← hh.map_eq,Measure.map_map (measurable_rawScore A) hh.measurable];rfl

omit [DecidableEq ρ] in
theorem scaled_length {N : ℝ} (hN : 0<N) (u : ρ→ℝ) :
    GaussianNorm.normSq (√N • u)=N*GaussianNorm.normSq u := by
  unfold GaussianNorm.normSq
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,sq_sqrt hN.le,Finset.mul_sum]

/-- In particular, with two external indices and their coordinate directions,
these are the original three-study comparisons. Means, precision and the
length in the competing registry may vary at every sample size. -/
theorem study_contact_errors {Γ : MultiFace.Full ι} {A : Matrix ι ι ℝ}
    {e f : ι→ℝ} {τ : ℝ}
    (c : SupportingContact {H : Matrix ι ι ℝ | H.PosDef}
      (fun p=>rankRate η τ (studyCov Γ) e p.2 p.1) (freeRate η τ (studyCov Γ) f))
    (a : η) (hτ : 0<τ) (hΓ : Γ.PosDef) (hA : A.IsSymm)
    (hsc : ∀ H : Matrix ι ι ℝ, H.PosDef→c.score H=(A*H).trace) (D E₀ : ℝ) :
    ∃ C>0, ∃ L₀>0, ∀ L≥L₀, ∀ d : ℕ, |(d:ℝ)-τ*L|≤D → ∀ N>0, ∀ θ : E (Fin d),
    (∀ u : Fin d→ℝ, L*c.bias-N*GaussianNorm.normSq u≤E₀ →
      ((MultiFace.original (N⁻¹ • Γ) (θ,rankMeans u e)).map (studyScore N A)).real
        (Ioi (L*c.score c.point))≤C/√L*exp (-L)) ∧
    (∀ u : Fin d→ℝ, ((MultiFace.original (N⁻¹ • Γ) (θ,rankMeans u f)).map (studyScore N A)).real
        (Iic (L*c.score c.point))≤C/√L*exp (-L)) := by
  obtain ⟨C,hC,L₀,h₀,hh⟩:=gaussian_contact_errors c a hτ (studyCov_posDef hΓ) hA hsc D E₀
  refine ⟨C,hC,L₀,h₀,?_⟩
  intro L hL d hd N hN θ
  obtain ⟨hn,hc⟩:=hh L hL d hd
  constructor
  · intro u hu
    rw [study_score_law hΓ.posSemidef hN]
    apply hn
    rwa [scaled_length hN]
  · intro u
    rw [study_score_law hΓ.posSemidef hN]
    exact hc _

end
end ConfidenceBalls.Contact
