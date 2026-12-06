module

public import ConfidenceBalls.GaussianOrbitFiber

/-! The configuration objective is monotone in the positive semidefinite
order and bounded by the trusted study. Both facts hold over the full,
unbounded cone of bias Grams. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology MatrixOrder

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

def configurationValues (G : Full ι) (τ : ℝ) (B : Matrix ι ι ℝ) : Set ℝ :=
  {z | ∃ S : Full ι,jointAccept (anchorOnly ι) G τ 1 S ∧ diagnosticAccept τ 1 (diag S) B ∧
       Fiber.value (diag S) (pt S)=z}

def configurationValue (G : Full ι) (τ : ℝ) (B : Matrix ι ι ℝ) :=
  sSup (insert 0 (configurationValues G τ B))

theorem configuration_bounded {G : Full ι} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ) (B : Matrix ι ι ℝ) :
    configurationBound G τ∈upperBounds (insert 0 (configurationValues G τ B)) := by
  intro z hz
  rcases mem_insert_iff.mp hz with rfl|⟨S,hs,_,rfl⟩
  · have hh:=Radial.upper_gt_mean hτ (k := 0) le_rfl (u := 1) zero_lt_one
    rw [add_zero] at hh
    exact mul_nonneg (hτ.le.trans hh.le) (hG.diag_pos (i := none)).le
  · have hH : (diag S).PosDef:=configuration_pd (G := G) (τ := τ) ⟨_,S,hs,rfl,rfl⟩
    have hh:=Fiber.lower hH (pt S) 0
    simpa [Fiber.loss,Gram.loss,pt] using hh.trans (by
      simpa [Fiber.loss,Gram.loss,pt] using configuration_cap hG hτ hs : Fiber.loss (diag S) (pt S) 0≤configurationBound G τ)

theorem configuration_nonneg {G : Full ι} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ) (B : Matrix ι ι ℝ) :
    0≤configurationValue G τ B :=
  le_csSup ⟨_,configuration_bounded hG hτ B⟩ (mem_insert 0 _)

theorem configuration_le_cap {G : Full ι} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ) (B : Matrix ι ι ℝ) :
    configurationValue G τ B≤configurationBound G τ :=
  csSup_le (insert_nonempty _ _) (configuration_bounded hG hτ B)

omit [DecidableEq η] in
theorem add_free_closed {G S : Full ι} {τ : ℝ} (M : Matrix η ι ℝ)
    (hj : jointAccept (anchorOnly ι) G τ 1 S) :
    jointAccept (anchorOnly ι) G τ 1 (S+freeGram M) := by
  obtain ⟨T,ht,hs,hc⟩:=hj
  have he : S+freeGram M-T=(S-T)+freeGram M:=by abel
  refine ⟨T,ht,he ▸ hs.add (Studies.diagnostic_gram_psd (freeRows M)),?_⟩
  have hh : (S+freeGram M-T).submatrix (anchorOnly ι) (anchorOnly ι)=(S-T).submatrix (anchorOnly ι) (anchorOnly ι) := by
    ext i j;change S none none+freeGram M none none-T none none=S none none-T none none
    rw [free_at_anchor,add_zero]
  rwa [hh]

omit [DecidableEq η] in
theorem diagnostic_add {H B : Matrix ι ι ℝ} {τ c : ℝ} (h : diagnosticAccept τ c H B)
    (Z : Matrix η ι ℝ) : diagnosticAccept τ c (H+Zᵀ*Z) (B+Zᵀ*Z) := by
  obtain ⟨T,Y,M,hT,hY,hM,hc⟩:=h
  let Y':=OrbitPadding.stack Y Z
  let M':=OrbitPadding.stack M Z
  apply diagnostic_of_orbit (η := (ι⊕ι)⊕η)
  have ys : Y'ᵀ*Y'=Studies.diagGram Y+Zᵀ*Z:=OrbitPadding.stack_gram Y Z
  have ms : M'ᵀ*M'=Studies.diagGram M+Zᵀ*Z:=OrbitPadding.stack_gram M Z
  refine ⟨T,Y',M',hT,by rw [ys,← hY];abel,by rw [ms,hM],?_⟩
  rw [white_energy]
  have he : Orbit.squaredDifference Y' M'=Orbit.squaredDifference Y M := by
    have yl (i : ι⊕ι) (j : ι) : Y' (.inl i) j=Y i j:=rfl
    have ml (i : ι⊕ι) (j : ι) : M' (.inl i) j=M i j:=rfl
    have yr (i : η) (j : ι) : Y' (.inr i) j=Z i j:=rfl
    have mr (i : η) (j : ι) : M' (.inr i) j=Z i j:=rfl
    simp [Orbit.squaredDifference,Fintype.sum_sum_type,yl,ml,yr,mr]
  rwa [he]

theorem configuration_mono {G : Full ι} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ)
    {B C : Matrix ι ι ℝ} (hin : (C-B).PosSemidef) : configurationValue G τ B≤configurationValue G τ C := by
  apply csSup_le (insert_nonempty _ _)
  intro z hz
  rcases mem_insert_iff.mp hz with rfl|⟨S,hs,hd,rfl⟩
  · exact configuration_nonneg hG hτ _
  let M:=CFC.sqrt (C-B)
  have hm : Mᵀ*M=C-B := by
    rw [show Mᵀ=M from (CFC.sqrt_nonneg (C-B)).isSelfAdjoint.isHermitian.isSymm.eq]
    exact CFC.sqrt_mul_sqrt_self _ hin.nonneg
  have hD : diag (S+freeGram M)=diag S+Mᵀ*M:=rfl
  have hc : diagnosticAccept τ 1 (diag (S+freeGram M)) C := by
    rw [hD];simpa only [hm,add_sub_cancel] using diagnostic_add hd M
  have hp : S.PosDef:=by obtain ⟨T,ht,hi,_⟩:=hs;simpa only [add_sub_cancel] using ht.add_posSemidef hi
  have hi := Studies.diagnostic_gram_psd (freeRows M)
  have hs' : (S+freeGram M-S).PosSemidef:=by rw [add_sub_cancel_left];exact hi
  refine (schur_mono hp (hp.add_posSemidef hi) hs').trans (le_csSup ⟨_,configuration_bounded hG hτ C⟩
    (mem_insert_of_mem _ ⟨S+freeGram M,add_free_closed M hs,hc,rfl⟩))

end
end ConfidenceBalls.MultiFace
