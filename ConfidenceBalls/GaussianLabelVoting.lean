module

public import ConfidenceBalls.GaussianLabelSeparationVote

/-! The two votes use the same raw observations. Their union keeps the
tangency test in the bounded contact layer and detects escape even when
the difference between the dimension and its leading approximation grows. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

abbrev exactShell (d : ℕ) (L : ℝ) (i : Fin 2) (b : ℝ) : Set (State (Fin d) (Fin 2)) :=
  nominal (freeFace i)∩Prod.snd ⁻¹' physicalOrbit (Fin d) L (spike b (registry i))

theorem combined_vote (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2) (hij : i≠j) :
    ∃ V : (n : ℕ)→Set (Data (Fin (d n)) (Fin 2)), (∀n,MeasurableSet (V n)) ∧
      (∀n, ∀t∈nominal (freeFace j), model G t (V n)≤partBudget (L n)+partBudget (L n)) ∧
      (∀ D : ℝ, ∀ᶠ n in atTop, ∀ b : ℝ,
        |(d n:ℝ)-τ*L n|+L n*|b-squaredContact τ (MultiFace.diag G) i j|≤D →
        ∀t∈exactShell (d n) (L n) i b, model G t (V n)ᶜ≤partBudget (L n)) ∧
      ∀ (b : ℕ→ℝ), (∀n,0≤b n) → Tendsto b atTop atTop →
        ∀ᶠ n in atTop, ∀t∈exactShell (d n) (L n) i (b n), model G t (V n)ᶜ≤partBudget (L n) := by
  obtain ⟨A,hA,hfalse,hnear⟩:=calibrated_vote d L hL hG hτ (by norm_num : (0:ℝ)<1/8) i j hij
  obtain ⟨s,U,hs,hU,hwrong,hfar⟩:=separation_vote d L hτ hL hv hG i j hij
  refine ⟨fun n=>A n∪U n,fun n=>(hA n).union (hU n),?_,?_,?_⟩
  · intro n ⟨θ,M⟩ hM
    have hh:=hfalse n θ (fun r=>M r j)
    rw [rank_face j M hM] at hh
    exact (measure_union_le _ _).trans (add_le_add hh (hwrong n θ M hM))
  · intro D
    filter_upwards [hnear D,hL.eventually_gt_atTop 0] with n hn hl
    intro b hb ⟨θ,M⟩ ht
    let B:=squaredContact τ (MultiFace.diag G) i j
    have had : |(d n:ℝ)-τ*L n|≤D:=by linarith [mul_nonneg hl.le (abs_nonneg (b-B))]
    have hlen:=square_rank_length hl i M ht.2
    have hclip : L n*B-GaussianNorm.normSq (fun r=>M r i)≤D:=by
      rw [hlen]
      have h:=mul_le_mul_of_nonneg_left (neg_le_abs (b-B)) hl.le
      linarith [abs_nonneg ((d n:ℝ)-τ*L n)]
    have hh:=hn had θ (fun r=>M r i) hclip
    rw [rank_face i M ht.1] at hh
    exact (measure_mono (compl_subset_compl.mpr (subset_union_left (t:=U n)))).trans hh
  · intro b hb htop
    have hbig : Tendsto (fun n=>s n*b n) atTop atTop:=hs.pos_mul_atTop one_pos htop
    filter_upwards [hfar,hbig.eventually_gt_atTop (squaredContact τ (MultiFace.diag G) i j)] with n hn h
    intro t ht
    exact (measure_mono (compl_subset_compl.mpr (subset_union_right (s:=A n)))).trans (hn _ (hb n) h t ht.2)

end
end ConfidenceBalls.Contact
