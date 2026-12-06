module

public import ConfidenceBalls.GaussianOrbitDesign

/-! Orthonormal changes of diagnostic columns transform the row design and
bias Gram together, preserving the Schur loss and the two variational
constraints. The trusted column is fixed. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

def liftBasis (U : Matrix ι ι ℝ) : Full ι
  | none,none=>1
  | none,some _=>0
  | some _,none=>0
  | some i,some j=>U i j

def rotateStudy (U : Matrix ι ι ℝ) (S : Full ι) := liftBasis U*S*(liftBasis U)ᵀ

omit [Fintype ι] [DecidableEq ι] in
theorem lift_transpose (U : Matrix ι ι ℝ) : (liftBasis U)ᵀ=liftBasis Uᵀ := by
  ext i j;cases i <;> cases j <;> rfl

omit [DecidableEq ι] in
theorem lift_mul (U V : Matrix ι ι ℝ) : liftBasis U*liftBasis V=liftBasis (U*V) := by
  ext i j;cases i <;> cases j <;> simp [Matrix.mul_apply,Fintype.sum_option,liftBasis]

omit [Fintype ι] in
theorem lift_one : liftBasis (1 : Matrix ι ι ℝ)=1 := by
  ext i j;cases i <;> cases j <;> simp [liftBasis,Matrix.one_apply]

omit [DecidableEq ι] in
theorem rotate_anchor (U : Matrix ι ι ℝ) (S : Full ι) : rotateStudy U S none none=S none none := by
  simp [rotateStudy,Matrix.mul_apply,Fintype.sum_option,liftBasis]

omit [DecidableEq ι] in
theorem rotate_diag (U : Matrix ι ι ℝ) (S : Full ι) : diag (rotateStudy U S)=U*diag S*Uᵀ := by
  ext i j;simp [diag,rotateStudy,Matrix.mul_apply,Fintype.sum_option,liftBasis]

omit [DecidableEq ι] in
theorem rotate_weight (U : Matrix ι ι ℝ) (w : ι→ℝ) : (liftBasis U)ᵀ*ᵥweights w=weights (Uᵀ*ᵥw) := by
  ext i;cases i <;> simp [Matrix.mulVec,dotProduct,Fintype.sum_option,liftBasis,weights]

theorem lift_orthogonal {U : Matrix ι ι ℝ} (hU : Uᵀ*U=1) :
    Function.Injective (liftBasis U).vecMul := by
  have he : (liftBasis U)ᵀ*liftBasis U=1:=by rw [lift_transpose,lift_mul,hU,lift_one]
  exact Matrix.vecMul_injective_of_isUnit (IsUnit.of_mul_eq_one_right _ he)

theorem undo_rotate {U : Matrix ι ι ℝ} (hU : Uᵀ*U=1) (S : Full ι) :
    rotateStudy Uᵀ (rotateStudy U S)=S := by
  have he : liftBasis Uᵀ*liftBasis U=1:=by rw [lift_mul,hU,lift_one]
  have ht : (liftBasis U)ᵀ*(liftBasis Uᵀ)ᵀ=1:=by rw [← Matrix.transpose_mul,he,Matrix.transpose_one]
  unfold rotateStudy
  calc
    _=(liftBasis Uᵀ*liftBasis U)*S*((liftBasis U)ᵀ*(liftBasis Uᵀ)ᵀ):=by simp only [Matrix.mul_assoc]
    _=_:=by rw [he,ht,one_mul,mul_one]

theorem rotate_joint {G S : Full ι} (hG : G.PosDef) {U : Matrix ι ι ℝ} (hU : Uᵀ*U=1)
    {τ c : ℝ} (hτ : 0<τ) (h : jointAccept (anchorOnly ι) G τ c S) :
    jointAccept (anchorOnly ι) (rotateStudy U G) τ c (rotateStudy U S) := by
  obtain ⟨T,ht,hs,hc⟩:=h
  have he : rotateStudy U S-rotateStudy U T=rotateStudy U (S-T):=by simp only [rotateStudy,Matrix.mul_sub,Matrix.sub_mul]
  have hi:=lift_orthogonal hU
  refine ⟨rotateStudy U T,congruence_posDef ht hi,?_,?_⟩
  · rw [he];simpa only [rotateStudy,conjTranspose_eq_transpose_of_trivial] using hs.mul_mul_conjTranspose_same (liftBasis U)
  · rw [anchor_penalty,rotate_anchor,he,rotate_anchor]
    rw [anchor_penalty] at hc
    exact (add_le_add (cost_contrast hG ht _ hi hτ) le_rfl).trans hc

theorem rotate_diagnostic {U H B : Matrix ι ι ℝ} (hU : Uᵀ*U=1) (hU' : U*Uᵀ=1)
    {τ c : ℝ} (hτ : 0<τ) (h : diagnosticAccept τ c H B) : diagnosticAccept τ c (U*H*Uᵀ) (U*B*Uᵀ) := by
  obtain ⟨T,Y,M,hT,hY,hM,hc⟩:=h
  have hi:=Matrix.vecMul_injective_of_isUnit (IsUnit.of_mul_eq_one_right Uᵀ hU)
  have gram (A : Matrix (ι⊕ι) ι ℝ) : Studies.diagGram (A*Uᵀ)=U*Studies.diagGram A*Uᵀ := by
    simp only [Studies.diagGram,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  have hw : U*(1 : Matrix ι ι ℝ)*Uᵀ=1:=by rw [Matrix.mul_one,hU']
  have he : Orbit.squaredDifference (Y*Uᵀ) (M*Uᵀ)=Orbit.squaredDifference Y M := by
    rw [← white_factor_trace,← white_factor_trace (Y := Y) (M := M)]
    simp only [factorTrace,inv_one,Matrix.mul_one,← Matrix.sub_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
      _=((Y-M)*(Uᵀ*U)*(Y-M)ᵀ).trace := by simp only [Matrix.mul_assoc]
      _=_:=by rw [hU,Matrix.mul_one]
  refine ⟨U*T*Uᵀ,Y*Uᵀ,M*Uᵀ,congruence_posDef hT hi,?_,by rw [gram,hM],?_⟩
  · rw [gram,← hY,Matrix.mul_add,Matrix.add_mul]
  · have hh:=cost_contrast Matrix.PosDef.one hT U hi hτ
    rw [hw] at hh
    rw [he];exact (add_le_add hh le_rfl).trans hc

theorem value_under_rotation {G : Full ι} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ)
    {U : Matrix ι ι ℝ} (hU : Uᵀ*U=1) (hU' : U*Uᵀ=1) (B : Matrix ι ι ℝ) :
    configurationValue G τ B≤configurationValue (rotateStudy U G) τ (U*B*Uᵀ) := by
  have hD : (rotateStudy U G).PosDef:=congruence_posDef hG (lift_orthogonal hU)
  apply csSup_le (insert_nonempty _ _)
  intro z hz
  rcases mem_insert_iff.mp hz with rfl|⟨S,hj,hd,rfl⟩
  · exact configuration_nonneg hD hτ _
  have hs : S.PosDef:=by obtain ⟨T,hT,hi,_⟩:=hj;simpa only [add_sub_cancel] using hT.add_posSemidef hi
  let V:=rotateStudy U S
  have ht : V.PosDef:=congruence_posDef hs (lift_orthogonal hU)
  have hsH : (diag S).PosDef:=hs.submatrix (Option.some_injective ι)
  have htH : (diag V).PosDef:=ht.submatrix (Option.some_injective ι)
  let w:=Fiber.center (diag V) (pt V)
  have hl:=Fiber.lower hsH (pt S) (Uᵀ*ᵥw)
  have he:=Fiber.attains htH (pt V)
  change Fiber.loss (diag V) (pt V) w=Fiber.value (diag V) (pt V) at he
  rw [fiber_loss ht.isHermitian.isSymm] at he
  rw [fiber_loss hs.isHermitian.isSymm,← rotate_weight] at hl
  have hval : Gram.loss S ((liftBasis U)ᵀ*ᵥweights w)=Gram.loss V (weights w) :=
    loss_factor (liftBasis U)ᵀ S (weights w) |>.trans (by rw [Matrix.transpose_transpose];rfl)
  refine (hl.trans_eq (hval.trans he)).trans (le_csSup ⟨_,configuration_bounded hD hτ _⟩ (mem_insert_of_mem _ ?_))
  refine ⟨V,rotate_joint hG hU hτ hj,?_,rfl⟩
  rw [show diag V=U*diag S*Uᵀ from rotate_diag U S]
  exact rotate_diagnostic hU hU' hτ hd

end
end ConfidenceBalls.MultiFace
