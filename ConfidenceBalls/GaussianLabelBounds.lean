module

public import ConfidenceBalls.GaussianLabelRule
public import ConfidenceBalls.GaussianOrbitCompact

/-! Compact bounds for every nominal witness with a bounded bias
Gram, for an arbitrary positive definite diagnostic covariance. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

theorem label_central_cap {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) {τ : ℝ} (hτ : 0<τ)
    (hc : wishartCost τ G T≤1) (j : ι) : T j j≤Radial.upperRadius τ 0 1*G.trace := by
  have hj : jointAccept id G τ 1 T := ⟨T,hT,by rw [sub_self];exact Matrix.PosSemidef.zero,by simpa using hc⟩
  let f : Unit→ι:=fun _=>j
  have hu:=reliable_marginal hG id Function.injective_id f (fun _ _ _=>Subsingleton.elim ..) hτ hj
  have hc' : jointAccept id (MultiGaussian.scalar (G j j)) τ 1 (MultiGaussian.scalar (T j j)):=hu
  have bound:=scalar_le_cut hτ (hG.diag_pos (i:=j)) (root_safe hτ (hG.diag_pos (i:=j))) hc'
  have hh:=Radial.upper_gt_mean hτ (k:=0) le_rfl (u:=1) zero_lt_one
  rw [add_zero] at hh
  exact bound.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun i=>G i i)
    (fun i _=>hG.posSemidef.diag_nonneg (i:=i)) (Finset.mem_univ _)) (hτ.le.trans hh.le))

theorem label_coordinate_energy {G : Matrix ι ι ℝ} (hG : G.PosDef) (x : ι→ℝ) (i : ι) :
    (x i)^2≤G i i*Gram.loss G⁻¹ x := by
  have h:=hG.star_dotProduct_mulVec_mul_le (Pi.single i 1) (G⁻¹*ᵥx)
  simp only [star_trivial,Gram.solve hG,single_one_dotProduct,mulVec_single_one,Matrix.col_apply] at h
  rw [dotProduct_comm (G⁻¹*ᵥx)] at h
  simpa only [sq,Gram.loss] using h

def labelDiagBound (η : Type*) [Fintype η] (G : Matrix ι ι ℝ) (τ b : ℝ) :=
  (Fintype.card η:ℝ)*(b+2*G.trace+3)^2+Radial.upperRadius τ 0 1*G.trace

omit [DecidableEq η] in
theorem label_witness_bounds {G : Matrix ι ι ℝ} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b)
    {B T : Matrix ι ι ℝ} (hB : ∀j,B j j≤b) (hT : T.PosDef) (Y M : Matrix η ι ℝ) (hM : Studies.diagGram M=B)
    (hc : wishartCost τ G T+(∑r,Gram.loss G⁻¹ ((Y-M) r))/2≤1) :
    (∀j,T j j≤Radial.upperRadius τ 0 1*G.trace) ∧ (∀i j,|Y i j|≤b+2*G.trace+3) ∧ (∀i j,|M i j|≤b+1) ∧
    ∀j,(Studies.diagGram Y+T) j j≤labelDiagBound η G τ b := by
  let E (r : η):=Gram.loss G⁻¹ ((Y-M) r)
  have he (r : η) : 0≤E r:=Gram.loss_nonneg hG.inv.posSemidef _
  have hn : 0≤∑r,E r:=Finset.sum_nonneg fun r _=>he r
  change wishartCost τ G T+(∑r,E r)/2≤1 at hc
  have ht:=cost_nonneg hG hT hτ
  have hcen j:=label_central_cap hG hT hτ (by linarith : wishartCost τ G T≤1) j
  have hmean (i : η) (j : ι) : |M i j|≤b+1 := by
    have hh:=entry_le_gram M i j
    rw [hM] at hh
    nlinarith [hB j,sq_abs (M i j),sq_nonneg (|M i j|-1)]
  have trg:=hG.posSemidef.trace_nonneg
  have hy (i : η) (j : ι) : |Y i j|≤b+2*G.trace+3 := by
    have h₁:=label_coordinate_energy hG ((Y-M) i) j
    change (Y i j-M i j)^2≤G j j*E i at h₁
    have ecap : E i≤2:=(Finset.single_le_sum (fun r _=>he r) (Finset.mem_univ i)).trans (by linarith)
    have h₂:=mul_le_mul_of_nonneg_left ecap (hG.posSemidef.diag_nonneg (i:=j))
    have hj : G j j≤G.trace:=Finset.single_le_sum (fun r _=>hG.posSemidef.diag_nonneg (i:=r)) (Finset.mem_univ _)
    have hdiff : |Y i j-M i j|≤2*G.trace+2 := by nlinarith only [h₁,h₂,hj,sq_nonneg (|Y i j-M i j|-1),sq_abs (Y i j-M i j)]
    calc
      _=|(Y i j-M i j)+M i j|:=by rw [sub_add_cancel]
      _≤|Y i j-M i j|+|M i j|:=abs_add_le ..
      _≤_:=by linarith [hmean i j]
  refine ⟨hcen,hy,hmean,fun j=>?_⟩
  have hy' (i : η) : (Y i j)^2≤(b+2*G.trace+3)^2:=by
    rw [← sq_abs];exact (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr (hy i j)
  have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hy' i)
  change (∑i,Y i j*Y i j)+T j j≤_
  simpa only [← sq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,labelDiagBound] using add_le_add hs (hcen j)

end
end ConfidenceBalls.MultiFace
