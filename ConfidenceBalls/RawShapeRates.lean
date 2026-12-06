module

public import ConfidenceBalls.RawShapeTuning

/-! The covariance pilot fits the sample budget at both probability
precisions. The contact conclusion controls its lost fraction on the
strictly finer scale obtained after multiplication by L. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

def weakShapeCut (β N L : ℝ) := (L/N)^(-(1/(2*(1+β))))
def contactShapeCut (β L : ℝ) := L^(2/β)

theorem weak_shape_rates {L : ℕ→ℝ} {n : ℕ→ℕ} {β K : ℝ} (hβ : 0<β) (hK : 0≤K)
    (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop, 0<n i)
    (hg : Tendsto (fun i => L i/(n i:ℝ)) atTop (𝓝 0)) :
    let T i := weakShapeCut β (n i) (L i)
    (∀ᶠ i in atTop,1≤T i) ∧ Tendsto (fun i => covError β K (T i)) atTop (𝓝 0) ∧
      Tendsto (fun i => (covRows β K (T i) (L i):ℝ)/n i) atTop (𝓝 0) := by
  let T i := weakShapeCut β (n i) (L i)
  let x i := L i/(n i:ℝ)
  let e := 1/(2*(1+β))
  let C := 4*(8+log 12)*(16*pairMomentConstant β K+2)
  have he : 0<e := by dsimp [e];positivity
  have hp : ∀ᶠ i in atTop, 0<x i ∧ x i≤1 := by
    filter_upwards [hL.eventually_gt_atTop 0,hn,hg.eventually_le_const zero_lt_one] with i hl hni hx
    exact ⟨div_pos hl (by exact_mod_cast hni),hx⟩
  have hT : ∀ᶠ i in atTop, 1≤T i := hp.mono (fun i h => one_le_rpow_of_pos_of_le_one_of_nonpos h.1 h.2 (neg_nonpos.mpr he.le))
  refine ⟨hT,?_,?_⟩
  · have H := (hg.rpow_const_nhds_zero (mul_pos he hβ)).const_mul (3*(1+pairMomentConstant β K)/2)
    simp only [mul_zero] at H
    apply H.congr'
    filter_upwards [hp] with i hi
    change 3*(1+pairMomentConstant β K)/2*(x i)^(e*β)=3*(1+pairMomentConstant β K)*((x i)^(-e))^(-β)/2
    rw [← rpow_mul hi.1.le,neg_mul_neg];ring
  · apply squeeze_zero' (Eventually.of_forall (fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _
      (by simpa using (hg.rpow_const_nhds_zero (by norm_num : (0:ℝ)<1/2)).const_mul C)
    filter_upwards [hT,hp,hL.eventually_ge_atTop 1] with i hTi hxi hLi
    have H := div_le_div_of_nonneg_right (covRows_bound hβ hK hTi hLi) (Nat.cast_nonneg (n i))
    apply H.trans_eq
    change C*L i*((x i)^(-e))^(1+β)/(n i:ℝ)=C*(x i)^(2⁻¹:ℝ)
    rw [show C*L i*((x i)^(-e))^(1+β)/(n i:ℝ)=C*(x i*((x i)^(-e))^(1+β)) by dsimp [x];ring]
    rw [← rpow_mul hxi.1.le,mul_comm (x i) ((x i)^_),← rpow_add_one hxi.1.ne']
    congr 2
    dsimp [e];field_simp [(by positivity : 0<(1+β)).ne'];ring

theorem contact_shape_rates {L : ℕ→ℝ} {n : ℕ→ℕ} {β K s : ℝ} (hβ : 0<β) (hK : 0≤K)
    (hs : 4+2/β≤s) (hL : Tendsto L atTop atTop)
    (hg : Tendsto (fun i => L i^s/(n i:ℝ)) atTop (𝓝 0)) :
    let T i := contactShapeCut β (L i)
    (∀ᶠ i in atTop,1≤T i) ∧ Tendsto (fun i => L i*covError β K (T i)) atTop (𝓝 0) ∧
      Tendsto (fun i => L i*((covRows β K (T i) (L i):ℝ)/n i)) atTop (𝓝 0) := by
  let T i := contactShapeCut β (L i)
  let C := 4*(8+log 12)*(16*pairMomentConstant β K+2)
  have hT : ∀ᶠ i in atTop,1≤T i := (hL.eventually_ge_atTop 1).mono (fun i hi => one_le_rpow hi (by positivity : 0≤2/β))
  refine ⟨hT,?_,?_⟩
  · have H := hL.inv_tendsto_atTop.const_mul (3*(1+pairMomentConstant β K)/2)
    simp only [mul_zero] at H
    apply H.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with i hi
    change 3*(1+pairMomentConstant β K)/2*(L i)⁻¹=L i*(3*(1+pairMomentConstant β K)*((L i)^(2/β))^(-β)/2)
    rw [← rpow_mul hi.le,show 2/β*(-β)=-(2:ℝ) by field_simp,Real.rpow_neg hi.le,Real.rpow_two]
    field_simp [hi.ne']
  · apply squeeze_zero' _ _ (by simpa using hg.const_mul C)
    · filter_upwards [hL.eventually_ge_atTop 0] with i hi
      positivity
    · filter_upwards [hT,hL.eventually_ge_atTop 1] with i hTi hi
      have hl := zero_lt_one.trans_le hi
      have H := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (covRows_bound hβ hK hTi hi) (Nat.cast_nonneg (n i))) hl.le
      apply H.trans
      have hC : 0≤C := by dsimp [C];have hh := covConstant_nonneg β hK; have := log_nonneg (by norm_num : (1:ℝ)≤12); positivity
      have H' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hi hs) (Nat.cast_nonneg (n i))) hC
      apply le_trans (le_of_eq _) H'
      change L i*(C*L i*((L i)^(2/β))^(1+β)/(n i:ℝ))=C*((L i)^(4+2/β)/(n i:ℝ))
      rw [← rpow_mul hl.le,show 4+2/β=2+2/β*(1+β) by field_simp;ring,Real.rpow_add hl,Real.rpow_two]
      ring

end
end ConfidenceBalls.Raw
