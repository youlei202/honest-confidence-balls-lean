module

public import ConfidenceBalls.MultiGaussianRate
public import ConfidenceBalls.FiberSelection

/-! Compact joint confidence fibers on a bounded observed diagnostic
region. The determinant inequality is closed even when a candidate
central Gram approaches the boundary of the positive definite cone. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Topology MatrixOrder

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def penaltyFace (G : Matrix ι ι ℝ) (f : κ→ι) (S T : Matrix ι ι ℝ) :=
  ((G.submatrix f f)⁻¹*(S-T).submatrix f f).trace/2

def detThreshold (G : Matrix ι ι ℝ) (f : κ→ι) (τ c : ℝ) (S T : Matrix ι ι ℝ) :=
  log G.det + (Fintype.card ι : ℝ)*log τ +
    ((G⁻¹*T).trace-τ*(Fintype.card ι : ℝ)+2*penaltyFace G f S T-2*c)/τ

theorem witness_iff (G : Matrix ι ι ℝ) (f : κ→ι) {τ c : ℝ} (hτ : 0<τ) (S T : Matrix ι ι ℝ) :
    (T.PosDef ∧ (S-T).PosSemidef ∧ wishartCost τ G T+penaltyFace G f S T≤c) ↔
      T.PosSemidef ∧ (S-T).PosSemidef ∧ exp (detThreshold G f τ c S T)≤T.det := by
  have he (hd : 0<T.det) : (wishartCost τ G T+penaltyFace G f S T≤c) ↔ exp (detThreshold G f τ c S T)≤T.det := by
    rw [← le_log_iff_exp_le hd,detThreshold,wishartCost]
    constructor <;> intro hh <;> field_simp at * <;> nlinarith
  constructor
  · rintro ⟨hp,hst,hc⟩
    exact ⟨hp.posSemidef,hst,(he hp.det_pos).mp hc⟩
  · rintro ⟨hp,hst,hc⟩
    have hd:0<T.det := (exp_pos _).trans_le hc
    exact ⟨hp.posDef_iff_det_ne_zero.mpr hd.ne',hst,(he hd).mpr hc⟩

omit [DecidableEq ι] in
theorem psd_abs (S : Matrix ι ι ℝ) (hs : S.PosSemidef) (i j : ι) :
    |S i j| ≤ (S i i+S j j)/2 := by
  classical
  let A:=CFC.sqrt S
  have hsym : A.IsSymm := (CFC.sqrt_nonneg S).isSelfAdjoint.isHermitian.isSymm
  have he : Aᵀ*A=S := by rw [hsym.eq];exact CFC.sqrt_mul_sqrt_self S hs.nonneg
  rw [← he]
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r _
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (A r i+A r j)],by nlinarith [sq_nonneg (A r i-A r j)]⟩

def cube (ι : Type*) (B : ℝ) : Set (Matrix ι ι ℝ) := univ.pi (fun _=>univ.pi (fun _=>Icc (-B) B))

omit [Fintype ι] [DecidableEq ι] in
theorem compact_cube (B : ℝ) : IsCompact (cube ι B) :=
  isCompact_univ_pi (fun _=>isCompact_univ_pi (fun _=>isCompact_Icc))

omit [Fintype ι] [DecidableEq ι] in
theorem cube_iff (S : Matrix ι ι ℝ) (B : ℝ) : S∈cube ι B ↔ ∀ i j,|S i j|≤B := by
  constructor
  · intro h i j;exact abs_le.mpr (h i (mem_univ i) j (mem_univ j))
  · intro h i _ j _;exact abs_le.mp (h i j)

omit [DecidableEq ι] in
theorem psd_cube {S T : Matrix ι ι ℝ} (hT : T.PosSemidef) (hs : (S-T).PosSemidef)
    {B : ℝ} (h : ∀j,S j j≤B) : T∈cube ι B := by
  apply (cube_iff ..).mpr
  intro i j
  have hi:=hs.diag_nonneg (i := i)
  have hj:=hs.diag_nonneg (i := j)
  change 0≤S i i-T i i at hi
  change 0≤S j j-T j j at hj
  exact (psd_abs T hT i j).trans (by linarith [h i,h j])

/-- The compact set of bounded full Grams that admit a reliable face
witness, obtained by projecting a compact set of pairs (S,T). -/
theorem compact_joint (G : Matrix ι ι ℝ) (f : κ→ι) {τ : ℝ} (hτ : 0<τ) (c B : ℝ) :
    IsCompact {S : Matrix ι ι ℝ | (∀i,S i i≤B) ∧ jointAccept f G τ c S} := by
  let C:=cube ι B
  let V : Set (Matrix ι ι ℝ × Matrix ι ι ℝ) :=
    {z | (∀i,z.1 i i≤B) ∧ z.2.PosSemidef ∧ (z.1-z.2).PosSemidef ∧
      exp (detThreshold G f τ c z.1 z.2)≤z.2.det}
  have closedV : IsClosed V := by
    have h₁ : IsClosed {z : Matrix ι ι ℝ × Matrix ι ι ℝ | ∀i,z.1 i i≤B} := by
      simp only [Set.ofPred_forall];exact isClosed_iInter fun i=>isClosed_le (by fun_prop) continuous_const
    have h₂ : IsClosed {z : Matrix ι ι ℝ × Matrix ι ι ℝ | z.2.PosSemidef} :=
      isClosed_setOfPred_posSemidef.preimage continuous_snd
    have h₃ : IsClosed {z : Matrix ι ι ℝ × Matrix ι ι ℝ | (z.1-z.2).PosSemidef} :=
      isClosed_setOfPred_posSemidef.preimage (continuous_fst.sub continuous_snd)
    have h₄ : IsClosed {z : Matrix ι ι ℝ × Matrix ι ι ℝ | exp (detThreshold G f τ c z.1 z.2)≤z.2.det} := by
      unfold detThreshold penaltyFace
      apply isClosed_le _ (by fun_prop)
      fun_prop
    exact h₁.inter (h₂.inter (h₃.inter h₄))
  have he : {S : Matrix ι ι ℝ | (∀i,S i i≤B) ∧ jointAccept f G τ c S}=Prod.fst '' ((C×ˢC)∩V) := by
    ext S
    constructor
    · rintro ⟨hd,T,ht,hs,hc⟩
      have hp : S.PosSemidef := by simpa using hs.add ht.posSemidef
      have hSC : S∈C := (cube_iff ..).mpr fun i j=>(psd_abs S hp i j).trans (by linarith [hd i,hd j])
      have hTC : T∈C := psd_cube ht.posSemidef hs hd
      exact ⟨(S,T),⟨⟨hSC,hTC⟩,hd,(witness_iff G f hτ S T).mp ⟨ht,hs,hc⟩⟩,rfl⟩
    · rintro ⟨⟨S,T⟩,⟨_,hd,hz⟩,rfl⟩
      exact ⟨hd,T,(witness_iff G f hτ S T).mpr hz⟩
  rw [he]
  exact (((compact_cube B).prod (compact_cube B)).inter_right closedV).image continuous_fst

end
end ConfidenceBalls.MultiGaussian
