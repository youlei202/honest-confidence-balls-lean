module

public import ConfidenceBalls.MultiGaussianContrasts

/-! Simultaneous calibration on every collection of true reliable
contrasts, including differences from an anchor. The same observation
also passes the factor test at each actual diagnostic bias Gram. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι κ ν η σ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype η] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] [DecidableEq η] [DecidableEq σ]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] [DecidableEq σ] in
theorem scaledGram_contrast (A : Matrix κ ι ℝ) (M : σ→ι→ℝ) (L : ℝ) :
    scaledGram L (color A M)=A*scaledGram L M*Aᵀ := by
  unfold scaledGram
  rw [scatter_matrix,scatter_matrix,color_matrix,transpose_mul,transpose_transpose,
    Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq η] in
theorem joint_of_orbit {G S B : Matrix ι ι ℝ} (hG : G.PosDef)
    (f : κ→ι) (hf : Function.Injective f) (h0 : ∀j,B (f j) (f j)=0) {a c : ℝ}
    (h : orbitAccept η G a c S B) : jointAccept f G a c S := by
  obtain ⟨T,Y,M,hT,hS,hB,hcost⟩:=h
  have hm (r : η) (j : κ) : M r (f j)=0 := by
    have hz : ∑s,(M s (f j))^2=0 := by simpa [← hB,Matrix.mul_apply,← sq] using h0 j
    have hle : (M r (f j))^2≤∑s,(M s (f j))^2 := Finset.single_le_sum (f := fun s=>(M s (f j))^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ r)
    nlinarith
  have hs : S-T=Yᵀ*Y := by rw [← hS,add_sub_cancel_right]
  refine ⟨T,hT,hs ▸ Studies.diagnostic_gram_psd Y,?_⟩
  have hg : (Yᵀ*Y).submatrix f f=scatter (columns f Y) := by rw [scatter_matrix];rfl
  rw [hs,hg,trace_scatter]
  apply le_trans _ hcost
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro r _
  have hx : columns f Y r = fun j=>(Y-M) r (f j) := by ext j;simp [columns,hm]
  rw [hx]
  exact mahalanobis_marginal hG f hf ((Y-M) r)

/-- Failure of either test for at least one full-row-rank contrast
matrix. Reliability is required only on the particular face under test. -/
def rejectContrasts (κ ν : Type*) [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
    (m : ℕ) (G : Matrix ι ι ℝ) (M : σ→ι→ℝ) (L Q : ℝ) : Set (σ→ι→ℝ) :=
  {X | ∃ A : Matrix κ ι ℝ, Function.Injective A.vecMul ∧
    ((∃ f : ν→κ, Function.Injective f ∧ (∀ r j,color A M r (f j)=0) ∧
       ¬jointAccept f (A*G*Aᵀ) ((m:ℝ)/L) Q (A*scaledGram L X*Aᵀ)) ∨
     (A*G*Aᵀ=1 ∧ ¬diagnosticAccept ((m:ℝ)/L) Q (A*scaledGram L X*Aᵀ) (A*scaledGram L M*Aᵀ)))}

private theorem full_orbit_pivot {G : Matrix ι ι ℝ} (hG : G.PosDef) (h₀ m : ℕ)
    (hk : Fintype.card ι≤h₀) (hd : Fintype.card σ=h₀+m) (M : σ→ι→ℝ) {L : ℝ} (hL : 0<L) (Q : ℝ) :
    (observed G M).real {X | ¬orbitAccept (Fin h₀) G ((m:ℝ)/L) Q (scaledGram L X) (scaledGram L M)} ≤
      (splitLaw (Fin m) (Fin h₀×ι) G).real (pivotOverflow (Fin m) (Fin h₀×ι) G L Q) := by
  let f : Fin 0→ι := Fin.elim0
  have hf : Function.Injective f := fun j=>Fin.elim0 j
  apply le_trans _ (noncentral_pivot hG h₀ m hk hd f hf M (fun _ j=>Fin.elim0 j) hL Q)
  exact measureReal_mono (fun _ hx=>Or.inr hx) (measure_ne_top (observed G M) _)

omit [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] [DecidableEq σ] in
private theorem contrast_mean_zero (M : σ→ι→ℝ) (A : Matrix κ ι ℝ) (f : ν→κ)
    (h : ∀r j,color A M r (f j)=0) (L : ℝ) (j : ν) : (A*scaledGram L M*Aᵀ) (f j) (f j)=0 := by
  rw [← scaledGram_contrast]
  change L⁻¹*scatter (color A M) (f j) (f j)=0
  simp [scatter_entry,h]

/-- A common finite-sample confidence guarantee for nominal and joint
face tests and orbit tests over all full-rank contrast designs at once. -/
theorem contrasts_pivot (κ ν : Type*) [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) (h₀ m : ℕ) (hk : Fintype.card ι≤h₀)
    (hd : Fintype.card σ=h₀+m) (hm : 0<m) (M : σ→ι→ℝ) {L : ℝ} (hL : 0<L) (Q : ℝ) :
    (observed G M).real (rejectContrasts κ ν m G M L Q) ≤
      (splitLaw (Fin m) (Fin h₀×ι) G).real (pivotOverflow (Fin m) (Fin h₀×ι) G L Q) := by
  apply le_trans _ (full_orbit_pivot hG h₀ m hk hd M hL Q)
  apply measureReal_mono _ (measure_ne_top (observed G M) _)
  rintro X ⟨A,hA,hx⟩ ho
  have hc:=orbit_contrast hG A hA (div_pos (by exact_mod_cast hm) hL) ho
  rcases hx with ⟨f,hf,hz,hr⟩|⟨hw,hr⟩
  · exact hr (joint_of_orbit (congruence_posDef hG hA) f hf (contrast_mean_zero M A f hz L) hc)
  · rw [hw] at hc
    exact hr (diagnostic_of_orbit hc)

/-- The cutoff tends to one and works uniformly over arbitrary means,
all retained studies, all valid faces, and all whitened diagnoses. -/
theorem contrasts_unit {G : Matrix ι ι ℝ} (hG : G.PosDef) (h₀ : ℕ) (hk : Fintype.card ι≤h₀)
    (m : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (ha : Tendsto (fun n=>(m n:ℝ)/L n) atTop (𝓝 τ)) :
    ∃ Q : ℕ→ℝ, Tendsto Q atTop (𝓝 1) ∧ (∀ n,1<Q n) ∧ ∀ᶠ n in atTop,
      ∀ (κ ν : Type*) [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
      (M : Fin (h₀+m n)→ι→ℝ), (observed G M).real (rejectContrasts κ ν (m n) G M (L n) (Q n))≤exp (-L n) := by
  obtain ⟨Q,hQ,hQ',hs⟩:=pivot_unit (Fin h₀×ι) hG m L hτ hL ha
  refine ⟨Q,hQ,hQ',?_⟩
  filter_upwards [hs,hL.eventually_gt_atTop 0,ha.eventually (lt_mem_nhds hτ)] with n hn hLn hr
  intro κ ν _ _ _ _ M
  have hm : 0<m n := by
    by_contra! hz
    have he : m n=0 := Nat.eq_zero_of_le_zero hz
    simp [he] at hr
  exact (contrasts_pivot κ ν hG h₀ (m n) hk (Fintype.card_fin _) hm M hLn (Q n)).trans hn

end
end ConfidenceBalls.MultiGaussian
