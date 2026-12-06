module

public import ConfidenceBalls.GaussianPower

/-! The per-coordinate power bound at small positive powers converges to
the Gaussian relative entropy. Its strict sublevels are open in the
dimension and squared displacement. -/

@[expose] public section

namespace ConfidenceBalls.GaussianPower

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

def unitBound (v s a b : ℝ) :=
  -a*log v/2+a*(v-1)/(2*(1-s*(v-1)))+(1+s)*b/(2*(1-s*(v-1)))

theorem moment_le {v s d b L : ℝ} (hd : 0 ≤ d) (hL : 0 < L)
    (hh : 0 < 1-s*(v-1)) :
    logMoment v s d b ≤ s*L*unitBound v s (d/L) (b/L) := by
  let h := 1-s*(v-1)
  have he : 1/h-1 = s*(v-1)/h := by dsimp [h]; field_simp; ring
  have hlog := log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [log_inv,← one_div,he] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ d/2 by positivity)
  dsimp [h] at hm
  unfold logMoment unitBound
  field_simp [hL.ne',hh.ne'] at hm ⊢
  nlinarith only [hm]

theorem unitBound_zero (v a b : ℝ) :
    unitBound v 0 a b = a*(v-1-log v)/2+b/2 := by simp [unitBound]; ring

theorem unitBound_continuous {v s : ℝ} (h : 1-s*(v-1) ≠ 0) (a b : ℝ) :
    ContinuousAt (fun x : ℝ × ℝ × ℝ => unitBound v x.1 x.2.1 x.2.2) (s,a,b) := by
  unfold unitBound
  fun_prop (disch := norm_num [h])

theorem choose_power {v a b c : ℝ} (hc : a*(v-1-log v)/2+b/2<c) :
    ∃ s > 0, 0 < 1-s*(v-1) ∧ unitBound v s a b < c := by
  have ht : Tendsto (fun s : ℝ => unitBound v s a b) (𝓝 0) (𝓝 (unitBound v 0 a b)) := by
    apply ContinuousAt.tendsto
    unfold unitBound
    fun_prop (disch := norm_num)
  rw [← unitBound_zero] at hc
  have hden : Tendsto (fun s : ℝ => 1-s*(v-1)) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const (v-1))
  have hpos := (hden.eventually_const_lt zero_lt_one).and (ht.eventually_lt_const hc)
  rcases ((eventually_nhdsWithin_of_eventually_nhds hpos).and
    (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioi 0)).exists with ⟨s,hs,hs'⟩
  exact ⟨s,hs',hs⟩

theorem threshold_bound {s u z L v d b : ℝ} (hs : 0 < s) (hL : 0 < L) (hd : 0 ≤ d)
    (hh : 0 < 1-s*(v-1)) (hu : unitBound v s (d/L) (b/L) ≤ u) :
    ENNReal.ofReal (exp (logMoment v s d b - s*(z*L))) ≤
      ENNReal.ofReal (exp (-(s*(z-u))*L)) := by
  apply ENNReal.ofReal_le_ofReal ∘ exp_le_exp.mpr
  have h := (moment_le hd hL hh).trans (mul_le_mul_of_nonneg_left hu (mul_pos hs hL).le)
  linarith

theorem test_error_vanish {ι : Type*} {l : Filter ι} {L : ι → ℝ} (hL : Tendsto L l atTop)
    {z u s C : ℝ} (hz : z < 1) (hu : u < z) (hs : 0 < s) :
    Tendsto (fun i => ENNReal.ofReal (C * exp (-(1-z)*L i)) +
      ENNReal.ofReal (exp (-(s*(z-u))*L i))) l (𝓝 0) := by
  have he (t : ℝ) (ht : 0 < t) : Tendsto (fun i => exp (-t*L i)) l (𝓝 0) :=
    tendsto_exp_atBot.comp (hL.const_mul_atTop_of_neg (neg_lt_zero.mpr ht))
  simpa using ((ENNReal.continuous_ofReal.tendsto _).comp
    ((he (1-z) (sub_pos.mpr hz)).const_mul C)).add
    ((ENNReal.continuous_ofReal.tendsto _).comp (he _ (mul_pos hs (sub_pos.mpr hu))))

end
end ConfidenceBalls.GaussianPower
