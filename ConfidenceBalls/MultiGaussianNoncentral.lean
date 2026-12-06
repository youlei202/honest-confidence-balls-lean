module

public import ConfidenceBalls.MultiGaussianCandidates

/-! Uniform confidence calibration of the reliable-column and fixed-bias-
Gram constraints for arbitrary Gaussian row means. Both constraints are
witnessed on the same event, without knowing the mean or its orientation. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory Filter TraceGaussian
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq κ] [DecidableEq σ]

def reject (h₀ m : ℕ) (f : κ→ι) (G : Matrix ι ι ℝ) (M : σ→ι→ℝ) (L Q : ℝ) : Set (σ→ι→ℝ) :=
  {X | ¬jointAccept f G ((m:ℝ)/L) Q (scaledGram L X) ∨
    ¬orbitAccept (Fin h₀) G ((m:ℝ)/L) Q (scaledGram L X) (scaledGram L M)}

/-- Exact finite-sample domination by a parameter-free pivot. The first
cost knows only its reliable face. The second uses the actual bias Gram.
The same statement holds if either cost is considered on its own. -/
theorem noncentral_pivot {G : Matrix ι ι ℝ} (hG : G.PosDef) (h₀ m : ℕ) (hk : Fintype.card ι≤h₀)
    (hd : Fintype.card σ=h₀+m) (f : κ→ι) (hf : Function.Injective f) (M : σ→ι→ℝ)
    (hz : ∀r j,M r (f j)=0) {L : ℝ} (hL : 0<L) (Q : ℝ) :
    (observed G M).real (reject h₀ m f G M L Q) ≤
      (splitLaw (Fin m) (Fin h₀×ι) G).real (pivotOverflow (Fin m) (Fin h₀×ι) G L Q) := by
  obtain ⟨A,hA,hcov⟩:=factor_of_posDef hG
  obtain ⟨U,hR,hS,ht⟩:=support_rotation (Matrix.of M) h₀ m hk hd
  let top (r : Fin h₀) := rotate U M (Sum.inl r)
  have tail (r : Fin m) : rotate U M (Sum.inr r)=0 := funext (ht r)
  have htop (r : Fin h₀) (j : κ) : top r (f j)=0 := by
    change ∑t,U (Sum.inl r) t*M t (f j)=0
    simp [hz]
  let g := generate U A M
  let ν := splitLaw (Fin m) (Fin h₀×ι) G
  have hl : MeasurePreserving g ν (observed G M) := generate_law hG hcov hS M
  have hme : MeasurableEmbedding g := hl.measurable.measurableEmbedding (generate_injective hR hA M)
  have hmean : scaledGram L M=scaledGram L top := by
    unfold scaledGram
    rw [← scatter_rotate hS M,scatter_split]
    have htail : scatter (fun r : Fin m=>rotate U M (Sum.inr r))=0 := by
      ext i j;simp [scatter_entry,tail]
    rw [htail,add_zero]
  have hsub : g ⁻¹' reject h₀ m f G M L Q ⊆ pivotOverflow (Fin m) (Fin h₀×ι) G L Q := by
    intro p hp
    by_contra hn
    let T := scaledGram L p.1
    let Y := top+color A (unflatten p.2)
    let V := scaledGram L Y
    let S := scaledGram L (g p)
    have hreject : ¬jointAccept f G ((m:ℝ)/L) Q S ∨ ¬orbitAccept (Fin h₀) G ((m:ℝ)/L) Q S (scaledGram L M) := hp
    change ¬(¬T.PosDef ∨ Q≤wishartCost ((Fintype.card (Fin m):ℝ)/L) G T+noiseEnergy p.2/L) at hn
    rw [Fintype.card_fin] at hn
    have hT : T.PosDef := of_not_not fun h=>hn (Or.inl h)
    have hcost : wishartCost ((m:ℝ)/L) G T+noiseEnergy p.2/L≤Q := (lt_of_not_ge (fun h=>hn (Or.inr h))).le
    have hid : S=V+T := by
      change L⁻¹ • scatter (generate U A M p)=_
      rw [← scatter_rotate hS (generate U A M p),rotate_generate hR,scatter_split,smul_add]
      have htl : (fun r : Fin m=>(rotate U M+assemble A p) (Sum.inr r))=p.1 := by funext r;change rotate U M (Sum.inr r)+p.1 r=p.1 r;rw [tail,zero_add]
      rw [htl];rfl
    have hV : V.PosSemidef := (show (scatter Y).PosSemidef from
      by rw [scatter_matrix]; simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self (Matrix.of Y)).smul (inv_nonneg.mpr hL.le)
    have hface : jointAccept f G ((m:ℝ)/L) Q S := by
      have hST : S-T=V := by rw [hid,add_sub_cancel_right]
      refine ⟨T,hT,hST ▸ hV,?_⟩
      rw [hST]
      exact (add_le_add le_rfl (face_penalty hG hcov f hf top p.2 htop hL)).trans hcost
    have horbit : orbitAccept (Fin h₀) G ((m:ℝ)/L) Q S (scaledGram L M) := by
      refine ⟨T,factorRows L Y,factorRows L top,hT,?_,?_,?_⟩
      · rw [factor_scatter _ hL];exact hid.symm
      · rw [factor_scatter _ hL,hmean]
      · exact (add_le_add le_rfl (orbit_penalty hG hcov top p.2 hL)).trans hcost
    exact hreject.elim (fun h=>h hface) (fun h=>h horbit)
  have he := hme.map_apply ν (reject h₀ m f G M L Q)
  rw [hl.map_eq] at he
  rw [measureReal_def,he]
  exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub)

/-- The confidence budget is chosen before the mean, its bias Gram and
the reliable face. The guarantee holds simultaneously for the joint and
orbit constraints being evaluated. -/
theorem noncentral_unit {G : Matrix ι ι ℝ} (hG : G.PosDef) (h₀ : ℕ) (hk : Fintype.card ι≤h₀)
    (m : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (ha : Tendsto (fun n=>(m n:ℝ)/L n) atTop (𝓝 τ)) :
    ∃ Q : ℕ→ℝ, Tendsto Q atTop (𝓝 1) ∧ (∀ n,1<Q n) ∧ ∀ᶠ n in atTop,
      ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (f : κ→ι), Function.Injective f →
      ∀ M : Fin (h₀+m n)→ι→ℝ, (∀r j,M r (f j)=0) →
      (observed G M).real (reject h₀ (m n) f G M (L n) (Q n))≤exp (-L n) := by
  obtain ⟨Q,hQ,hQ',hs⟩:=pivot_unit (Fin h₀×ι) hG m L hτ hL ha
  refine ⟨Q,hQ,hQ',?_⟩
  filter_upwards [hs,hL.eventually_gt_atTop 0] with n hn hLn
  intro κ _ _ f hf M hM
  exact (noncentral_pivot hG h₀ (m n) hk (Fintype.card_fin _) f hf M hM hLn (Q n)).trans hn

end
end ConfidenceBalls.MultiGaussian
