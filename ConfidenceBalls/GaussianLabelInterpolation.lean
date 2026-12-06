module

public import ConfidenceBalls.GaussianLabelUnits

/-! Convex interpolation on a fixed nominal Gram. Distinct mean
orientations are stacked on fresh rows, preserving the promised Gram.
The same interpolation of all label Grams preserves their common diagnostic. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι η κ γ Jd : Type*} [Fintype ι] [Fintype η] [Fintype κ] [Fintype γ] [Fintype Jd]
  [DecidableEq ι] [DecidableEq η] [DecidableEq κ] [DecidableEq γ]

theorem joint_mix_cost (f : κ→ι) (G : Matrix ι ι ℝ) {τ z w a b : ℝ} (hτ : 0<τ)
    {S V : Matrix ι ι ℝ} (hs : jointAccept f G τ z S) (hv : jointAccept f G τ w V)
    (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    jointAccept f G τ (a*z+b*w) (a•S+b•V) := by
  obtain ⟨T,ht,h₁,h₂⟩:=hs
  obtain ⟨U,hu,h₃,h₄⟩:=hv
  have he : a•S+b•V-(a•T+b•U)=a•(S-T)+b•(V-U) := by simp only [smul_sub];abel
  refine ⟨a•T+b•U,mix_posdef ht hu ha hb hab,he ▸ (h₁.smul ha).add (h₃.smul hb),?_⟩
  rw [he,show (a•(S-T)+b•(V-U)).submatrix f f=a•(S-T).submatrix f f+b•(V-U).submatrix f f from rfl,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  linarith only [cost_mix (G:=G) ht hu hτ ha hb hab,mul_le_mul_of_nonneg_left h₂ ha,mul_le_mul_of_nonneg_left h₄ hb]

def combineFactors (a b : ℝ) (X : Matrix η ι ℝ) (Y : Matrix γ ι ℝ) :=
  OrbitPadding.stack (√a•X) (√b•Y)

omit [Fintype ι] [DecidableEq ι] [DecidableEq η] [DecidableEq γ] in
theorem combine_gram {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (X : Matrix η ι ℝ) (Y : Matrix γ ι ℝ) :
    (combineFactors a b X Y)ᵀ*combineFactors a b X Y=a•(Xᵀ*X)+b•(Yᵀ*Y) := by
  exact (OrbitPadding.stack_gram _ _).trans (congrArg₂ (·+·) (scaled_factor_gram X ha) (scaled_factor_gram Y hb))

omit [DecidableEq η] [DecidableEq γ] in
theorem combine_displacements {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (G : Matrix ι ι ℝ)
    (Y M : Matrix η ι ℝ) (Z N : Matrix γ ι ℝ) :
    (∑r,Gram.loss G⁻¹ ((combineFactors a b Y Z-combineFactors a b M N) r))=
      a*(∑r,Gram.loss G⁻¹ ((Y-M) r))+b*(∑r,Gram.loss G⁻¹ ((Z-N) r)) := by
  rw [Fintype.sum_sum_type,Finset.mul_sum,Finset.mul_sum]
  have hsc (s : ℝ) (hs : 0≤s) (x y : ι→ℝ) :
      Gram.loss G⁻¹ ((√s)•x-(√s)•y)=s*Gram.loss G⁻¹ (x-y) := by
    rw [← smul_sub]
    simp only [Gram.loss,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,← mul_assoc,Real.mul_self_sqrt hs]
  apply congrArg₂ (·+·)
  · exact Finset.sum_congr rfl fun r _=>hsc a ha (Y r) (M r)
  · exact Finset.sum_congr rfl fun r _=>hsc b hb (Z r) (N r)

omit [DecidableEq η] [DecidableEq γ] in
theorem orbit_mix_cost (G : Matrix ι ι ℝ) {τ z w a b : ℝ} (hτ : 0<τ) {H K B : Matrix ι ι ℝ}
    (hs : orbitAccept η G τ z H B) (hv : orbitAccept γ G τ w K B) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    orbitAccept (η ⊕ γ) G τ (a*z+b*w) (a•H+b•K) B := by
  obtain ⟨T,Y,M,hT,hY,hM,h₁⟩:=hs
  obtain ⟨U,Z,N,hU,hZ,hN,h₂⟩:=hv
  refine ⟨a•T+b•U,combineFactors a b Y Z,combineFactors a b M N,mix_posdef hT hU ha hb hab,?_,?_,?_⟩
  · rw [combine_gram ha hb,← hY,← hZ,smul_add,smul_add];abel
  · rw [combine_gram ha hb,hM,hN,← add_smul,hab,one_smul]
  · rw [combine_displacements ha hb]
    linarith only [cost_mix (G:=G) hT hU hτ ha hb hab,mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb]

theorem mixture_value_lower {H K : Matrix ι ι ℝ} (hH : H.PosDef) (hK : K.PosDef)
    (Vs Ds : Jd→Full ι) (hD : ∀j,(Ds j).PosSemidef) (hd : ∀j,diag (Ds j)=K)
    (p : Jd→ℝ) (hp : ∀j,0≤p j) (h1 : ∑j,p j=1) {a b : ℝ} (ha : 0<a) (hb : 0≤b) :
    a*Fiber.value H (∑j,p j•pt (Vs j)) ≤
      Fiber.value (a•H+b•K) (∑j,p j•pt (a•Vs j+b•Ds j)) := by
  let V:=∑j,p j•pt (Vs j)
  let D:=∑j,p j•pt (Ds j)
  let w:=Fiber.center (a•H+b•K) (a•V+b•D)
  have he : (∑j,p j•pt (a•Vs j+b•Ds j))=a•V+b•D := by
    have hh j : pt (a•Vs j+b•Ds j)=a•pt (Vs j)+b•pt (Ds j) := rfl
    simp only [hh,smul_add,Finset.sum_add_distrib,Finset.smul_sum,V,D]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> exact smul_comm _ _ _
  have lossadd : Fiber.loss (a•H+b•K) (a•V+b•D) w=a*Fiber.loss H V w+b*Fiber.loss K D w := by
    simp only [Fiber.loss,Gram.loss,Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,smul_eq_mul,
      add_dotProduct,smul_dotProduct,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul];ring
  have nonneg : 0≤Fiber.loss K D w := by
    have hh : Fiber.loss K D w=∑j,p j*Fiber.loss K (pt (Ds j)) w := by
      simp only [D,Fiber.loss,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        sum_dotProduct,smul_dotProduct,Finset.mul_sum,Finset.sum_add_distrib,mul_add,← Finset.sum_mul,h1,one_mul]
      congr 2
      apply Finset.sum_congr rfl
      intro i _;ring
    rw [hh]
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (hp j)
    rw [← hd j,fiber_loss (hD j).isHermitian.isSymm]
    exact Gram.loss_nonneg (hD j) _
  rw [he,← Fiber.attains ((hH.smul ha).add_posSemidef (hK.posSemidef.smul hb))]
  change a*Fiber.value H V≤Fiber.loss (a•H+b•K) (a•V+b•D) w
  rw [lossadd]
  exact (mul_le_mul_of_nonneg_left (Fiber.lower hH V w) ha.le).trans (le_add_of_nonneg_right (mul_nonneg hb nonneg))

end
end ConfidenceBalls.MultiFace
