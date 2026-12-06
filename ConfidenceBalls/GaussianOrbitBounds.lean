module

public import ConfidenceBalls.GaussianOrbitPointwise

/-! Compact bounds on every nominal witness with bounded bias Gram,
including at rank changes. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

omit [DecidableEq ι] [DecidableEq η] [Fintype ι] in
theorem entry_le_gram (X : Matrix η ι ℝ) (i : η) (j : ι) : (X i j)^2≤Studies.diagGram X j j := by
  change _≤∑ r,X r j*X r j
  simpa only [← sq] using Finset.single_le_sum (fun r _=>mul_self_nonneg (X r j)) (Finset.mem_univ i)

omit [DecidableEq ι] [DecidableEq η] in
theorem entry_le_displacement (X M : Matrix η ι ℝ) (i : η) (j : ι) :
    (X i j-M i j)^2≤Orbit.squaredDifference X M := by
  have hj (k : ι) (r : η) : 0≤(X r k-M r k)^2:=sq_nonneg _
  exact (Finset.single_le_sum (fun r _=>hj j r) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (fun k _=>Finset.sum_nonneg fun r _=>hj k r) (Finset.mem_univ j))

theorem center_cap {T : Matrix ι ι ℝ} (hT : T.PosDef) {τ : ℝ} (hτ : 0<τ)
    (hc : wishartCost τ 1 T≤1) (j : ι) : T j j≤Radial.upperRadius τ 0 1 := by
  have hj : jointAccept id (1 : Matrix ι ι ℝ) τ 1 T :=
    ⟨T,hT,by rw [sub_self];exact Matrix.PosSemidef.zero,by simpa using hc⟩
  let f : Unit→ι:=fun _=>j
  have h:=reliable_marginal Matrix.PosDef.one id Function.injective_id f (fun _ _ _=>Subsingleton.elim ..) hτ hj
  have hsub : (1 : Matrix ι ι ℝ).submatrix (id ∘ f) (id ∘ f)=MultiGaussian.scalar 1:=by
    ext i k;change (1:Matrix ι ι ℝ) j j=1;simp
  rw [hsub] at h
  have hh : jointAccept id (MultiGaussian.scalar 1) τ 1 (MultiGaussian.scalar (T j j)):=h
  simpa using scalar_le_cut hτ zero_lt_one (root_safe hτ zero_lt_one) hh

def nominalDiagCap (ι : Type*) [Fintype ι] (τ b : ℝ) :=
  (Fintype.card (ι⊕ι):ℝ)*(b+3)^2+Radial.upperRadius τ 0 1

theorem nominal_witness_bounds {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) {B T : Matrix ι ι ℝ}
    (hB : ∀j,B j j≤b) (hT : T.PosDef) (Y M : Matrix (ι⊕ι) ι ℝ) (hM : Studies.diagGram M=B)
    (hc : wishartCost τ 1 T+Orbit.squaredDifference Y M/2≤1) :
    (∀j,T j j≤Radial.upperRadius τ 0 1) ∧ (∀i j,|Y i j|≤b+3) ∧ (∀i j,|M i j|≤b+1) ∧
    ∀j,(Studies.diagGram Y+T) j j≤nominalDiagCap ι τ b := by
  have hnon : 0≤Orbit.squaredDifference Y M:=Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _
  have ht:=cost_nonneg Matrix.PosDef.one hT hτ
  have hcen j:=center_cap hT hτ (by linarith : wishartCost τ 1 T≤1) j
  have hmean (i : ι⊕ι) (j : ι) : |M i j|≤b+1 := by
    have hh:=entry_le_gram M i j
    rw [hM] at hh
    nlinarith [hB j,sq_abs (M i j),sq_nonneg (|M i j|-1)]
  have hy (i : ι⊕ι) (j : ι) : |Y i j|≤b+3 := by
    have hh:=entry_le_displacement Y M i j
    have hd : |Y i j-M i j|≤2:=by nlinarith [sq_abs (Y i j-M i j),sq_nonneg (|Y i j-M i j|-1)]
    calc
      _=|(Y i j-M i j)+M i j|:=by rw [sub_add_cancel]
      _≤|Y i j-M i j|+|M i j|:=abs_add_le ..
      _≤b+3:=by linarith [hmean i j]
  refine ⟨hcen,hy,hmean,fun j=>?_⟩
  have hz (i : ι⊕ι) : (Y i j)^2≤(b+3)^2:=by
    rw [← sq_abs];exact (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr (hy i j)
  have hs:=Finset.sum_le_sum (s := Finset.univ) (fun i _=>hz i)
  change (∑i,Y i j*Y i j)+T j j≤_
  simpa only [← sq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nominalDiagCap] using add_le_add hs (hcen j)

end
end ConfidenceBalls.MultiFace
