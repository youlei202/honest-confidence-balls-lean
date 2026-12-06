module

public import ConfidenceBalls.RawBallDecision

/-! Confidence exponent inflation for the actual kernel. At a contact the
increase is the fixed constant log 4. Away from contact the relative
change in the exponent tends to zero. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

def weakLevel (L e : ℝ) := L+max e 0+log 4

theorem weakLevel_ratio {L e : ℕ→ℝ} (hL : Tendsto L atTop atTop) (he : Tendsto (fun i => e i/L i) atTop (𝓝 0)) :
    Tendsto (fun i => weakLevel (L i) (e i)/L i) atTop (𝓝 1) := by
  have H := he.max (tendsto_const_nhds (x := (0:ℝ)))
  simp only [max_self] at H
  have hh := (H.add ((tendsto_const_nhds (x := log 4)).div_atTop hL)).const_add 1
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with i hi
  rw [weakLevel,add_div,add_div,div_self hi.ne']
  rcases le_total (e i) 0 with h|h
  · rw [max_eq_right h,max_eq_right (div_nonpos_of_nonpos_of_nonneg h hi.le),zero_div];ring
  · rw [max_eq_left h,max_eq_left (div_nonneg h hi.le)];ring

theorem split_tail_budget {L e l : ℝ} (hL : log 4≤L)
    (hfirst : exp (e-l)≤exp (-L)/2) :
    ENNReal.ofReal (exp e)*ENNReal.ofReal (exp (-l))+ENNReal.ofReal (exp (-2*L))+ENNReal.ofReal (exp (-5*L))≤
      ENNReal.ofReal (exp (-L)) := by
  rw [← ENNReal.ofReal_mul (exp_nonneg _),← exp_add,← ENNReal.ofReal_add (exp_nonneg _) (exp_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hL₀ : 0≤L := (log_nonneg (by norm_num : (1:ℝ)≤4)).trans hL
  have ht : exp (-2*L)≤exp (-L)/4 := by
    have H := exp_le_exp.mpr (neg_le_neg hL)
    rw [exp_neg (log 4),exp_log (by norm_num : (0:ℝ)<4)] at H
    rw [show -2*L=(-L)+(-L) by ring,exp_add]
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left H (exp_nonneg (-L))
  have ht' := (exp_le_exp.mpr (by linarith only [hL₀] : -5*L≤-2*L)).trans ht
  change exp (e+-l)+exp (-2*L)+exp (-5*L)≤_
  rw [← sub_eq_add_neg]
  linarith only [hfirst,ht,ht']

theorem weak_budget {L e : ℝ} (hL : log 4≤L) :
    ENNReal.ofReal (exp e)*ENNReal.ofReal (exp (-weakLevel L e))+ENNReal.ofReal (exp (-2*L))+ENNReal.ofReal (exp (-5*L))≤
      ENNReal.ofReal (exp (-L)) := by
  apply split_tail_budget hL
  have he : e-weakLevel L e≤-L-log 4 := by unfold weakLevel;linarith only [le_max_left e 0]
  apply (exp_le_exp.mpr he).trans
  rw [exp_sub,exp_log (by norm_num : (0:ℝ)<4)]
  linarith only [exp_nonneg (-L)]

theorem contact_budget {L e : ℝ} (hL : log 4≤L) (he : e≤log 2) :
    ENNReal.ofReal (exp e)*ENNReal.ofReal (exp (-(L+log 4)))+ENNReal.ofReal (exp (-2*L))+ENNReal.ofReal (exp (-5*L))≤
      ENNReal.ofReal (exp (-L)) := by
  apply split_tail_budget hL
  apply (exp_le_exp.mpr (by linarith only [he] : e-(L+log 4)≤(-L)+log 2-log 4)).trans
  rw [exp_sub,exp_add,exp_log (by norm_num : (0:ℝ)<4),exp_log (by norm_num : (0:ℝ)<2)]
  ring_nf;exact le_rfl

end
end ConfidenceBalls.Raw
