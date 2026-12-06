module

public import ConfidenceBalls.TraceCriterionLimits
public import ConfidenceBalls.TraceGain

/-! Quantitative sufficiency of the removable trace criterion,
uniformly across all covariance spectra and dimensions. -/

@[expose] public section

namespace ConfidenceBalls.TraceCriterion

open Matrix Real Set TraceGaussian TraceExperiment TraceQuantile
open scoped ENNReal

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
theorem trace_fraction_range {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ)
    (hn : C+K*Kᵀ≠0) {L : ℝ} (hL : 0<L) :
    0 ≤ (K*Kᵀ).trace/scale (C+K*Kᵀ) L ∧ (K*Kᵀ).trace/scale (C+K*Kᵀ) L≤1 := by
  let T := C+K*Kᵀ
  have hs : (K*Kᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose K
  have ht : 0<T.trace := positive_trace (hC.add hs) hn
  have hQ : 0<scale T L := add_pos_of_pos_of_nonneg ht (mul_nonneg hL.le (norm_nonneg _))
  refine ⟨div_nonneg hs.trace_nonneg hQ.le,(div_le_one hQ).mpr ?_⟩
  have htr : (K*Kᵀ).trace≤T.trace := by dsimp [T];rw [Matrix.trace_add];exact le_add_of_nonneg_left hC.trace_nonneg
  exact htr.trans (le_add_of_nonneg_right (mul_nonneg hL.le (norm_nonneg _)))

/-- A fixed positive trace fraction implies one strict radius improvement
for every covariance geometry once the exponent reaches a universal
threshold depending only on the trace fraction. -/
theorem uniform_gain {α : ℝ} (hα : 0<α) :
    ∃ c ∈ Ioo (0:ℝ) 1, ∃ M>0,
      ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
        {C : Matrix ι ι ℝ} (_ : C.PosSemidef) (K : Matrix ι κ ℝ)
        (_ : C+K*Kᵀ≠0) {L : ℝ}, M≤L → α≤(K*Kᵀ).trace/scale (C+K*Kᵀ) L →
        (width C K L).toReal/normQuantile 0 (C+K*Kᵀ) L ≤ c := by
  let β := min α 1
  have hb : 0<β := lt_min hα zero_lt_one
  have hb' : β≤1 := min_le_right ..
  obtain ⟨D,hD,M₀,hM₀,c₀,hc₀,H⟩ := high_uniform hb hb'
  obtain ⟨γ,J,hγ,hγ',B⟩ := TraceGain.bounded_gain hD.le hb
  obtain ⟨M₁,hM₁,c₁,hc₁,F⟩ := gain_to_quantile hγ hγ'
  let c := max c₀ c₁
  let M := max M₀ (max J M₁)
  have hc : c ∈ Ioo (0:ℝ) 1 := ⟨hc₀.1.trans_le (le_max_left ..),max_lt hc₀.2 hc₁.2⟩
  refine ⟨c,hc,M,hM₀.trans_le (le_max_left ..),?_⟩
  intro i j _ _ _ _ C hC K hn L hL hratio
  let T := C+K*Kᵀ
  let S := K*Kᵀ
  have hs : S.PosSemidef := by simpa [S] using Matrix.posSemidef_self_mul_conjTranspose K
  have hT : T.PosSemidef := hC.add hs
  have h₀ : M₀≤L := (le_max_left ..).trans hL
  have hJ : J≤L := (le_max_left J M₁).trans ((le_max_right ..).trans hL)
  have h₁ : M₁≤L := (le_max_right J M₁).trans ((le_max_right ..).trans hL)
  have hl := hM₀.trans_le h₀
  have hσ := mul_nonneg hl.le (norm_nonneg (mat T))
  have hq := center_norm_nonneg hT hl
  have hQ : 0<scale T L := add_pos_of_pos_of_nonneg (positive_trace hT hn) hσ
  have hβ : β*scale T L ≤ S.trace := (le_div_iff₀ hQ).mp ((min_le_left α 1).trans hratio)
  have hh : (width C K L).toReal≤c*normQuantile 0 T L := by
    by_cases h : D*(L*‖mat T‖)≤T.trace
    · have hG := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hσ (a := T.trace)) hb.le).trans hβ
      exact (H hC K hT rfl hn h₀ h hG).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hq)
    · have hG := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hT.trace_nonneg (a := L*‖mat T‖)) hb.le).trans hβ
      have hw := B hC K hT rfl hn hJ (le_of_not_ge h) hG
      exact (F hT hn h₁ hw).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hq)
  rcases hq.eq_or_lt with he|ht
  · rw [← he,div_zero]
    exact hc.1.le
  · exact (div_le_iff₀ ht).mpr hh

end
end ConfidenceBalls.TraceCriterion
