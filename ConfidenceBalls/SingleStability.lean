module

public import ConfidenceBalls.Profile
public import ConfidenceBalls.RadialLimits

/-! A finite-sample two-study Gram sublevel can be compared directly to
the limiting sublevel by scaling and interpolating with a typical Gram.
This comparison is uniform in the size of the observed discrepancy. -/

@[expose] public section

namespace ConfidenceBalls.OneSource

open Real Set Filter
open scoped Topology

noncomputable section

def splitCost (a a' : ℝ) (S : Gram) : ℝ :=
  (S.x-a')/2-a'/2*log (residual S/a')+oneSide a S.y

theorem oneSide_mono_dim {a a' y : ℝ} (ha' : 0 < a') (h : a' ≤ a) (hy : 0 < y) :
    oneSide a' y ≤ oneSide a y := by
  obtain ⟨t,ht,he⟩ := (oneSide_greatest ha' hy).1
  have htarget := (oneSide_greatest (ha'.trans_le h) hy).2 ⟨t,ht,rfl⟩
  have hlog := log_nonneg (show 1 ≤ 1-2*t by change t ≤ 0 at ht; linarith)
  rw [← he]
  exact (by
    unfold Radial.tilt
    linarith only [mul_nonneg (sub_nonneg.mpr h) hlog] :
    Radial.tilt a' 0 y t ≤ Radial.tilt a 0 y t).trans htarget

theorem cost_le_split {a a' : ℝ} (ha' : 0 < a') (hle : a' ≤ a) {S : Gram} (hS : PD S) :
    cost a' S ≤ splitCost a a' S := by
  unfold cost splitCost
  linarith only [oneSide_mono_dim ha' hle hS.1]

def scale (c : ℝ) (S : Gram) : Gram := ⟨c*S.x,c*S.z,c*S.y⟩

theorem scale_residual (S : Gram) {c : ℝ} (hc : 0 < c) (hy : 0 < S.y) :
    residual (scale c S) = c*residual S := by
  dsimp [residual,scale]
  field_simp

theorem scale_pd {S : Gram} (hS : PD S) {c : ℝ} (hc : 0 < c) : PD (scale c S) :=
  ⟨mul_pos hc hS.1,(scale_residual S hc hS.1).symm ▸ mul_pos hc hS.2⟩

theorem scale_diag (c : ℝ) (S : Gram) : diagnostic (scale c S) = c*diagnostic S := by
  dsimp [scale,diagnostic]
  ring

theorem scale_value {c : ℝ} {S : Gram} (hc : 0 < c) (hS : PD S) :
    value (scale c S) = c*value S := by
  unfold value
  rw [scale_diag]
  change c*S.x-(c*S.x-c*S.z)^2/(c*diagnostic S)=_
  field_simp [(diagnostic_pos hS).ne',hc.ne']

theorem scale_cost {a c : ℝ} {S : Gram} (ha : 0 < a) (hc : 0 < c) (hS : PD S) :
    cost (c*a) (scale c S) = c*cost a S := by
  have he (r : ℝ) : c*r/(c*a)=r/a := by field_simp
  rw [cost,scale_residual S hc hS.1,he]
  simp only [cost,oneSide,scale,mul_lt_mul_iff_right₀ hc,he]
  split_ifs <;> ring

def typical (a B : ℝ) : Gram := ⟨a,0,a+B⟩

theorem typical_pd {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) : PD (typical a B) :=
  ⟨by dsimp [typical]; positivity,by simpa [typical,residual] using ha⟩

theorem typical_cost {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) : cost a (typical a B) = 0 := by
  simp [cost,typical,residual,oneSide,not_lt.mpr (le_add_of_nonneg_right hB : a ≤ a+B),ha.ne']

theorem typical_diagnostic (a B : ℝ) : diagnostic (typical a B) = 2*a+B := by
  dsimp [typical,diagnostic]
  ring

private theorem oneSide_anti_y {a y y' : ℝ} (ha : 0 < a) (hy : 0 < y) (hle : y ≤ y') :
    oneSide a y' ≤ oneSide a y := by
  obtain ⟨t,ht,he⟩ := (oneSide_greatest ha (hy.trans_le hle)).1
  have hd := (oneSide_greatest ha hy).2 ⟨t,ht,rfl⟩
  rw [← he]
  exact (by unfold Radial.tilt; linarith only [mul_le_mul_of_nonpos_left hle (show t ≤ 0 from ht)] :
    Radial.tilt a 0 y' t ≤ Radial.tilt a 0 y t).trans hd

/-- Extending only the auxiliary diagonal increases the diagnostic to a chosen
level. The joint cost can only decrease and the optimal squared loss can only increase. -/
theorem extend_diagnostic {a : ℝ} (ha : 0 < a) {S : Gram} (hS : PD S) {t : ℝ}
    (ht : diagnostic S ≤ t) :
    ∃ V : Gram, PD V ∧ diagnostic V=t ∧ cost a V ≤ cost a S ∧ value S ≤ value V := by
  let V : Gram := ⟨S.x,S.z,S.y+(t-diagnostic S)⟩
  have hy : S.y ≤ V.y := by dsimp [V]; linarith
  have hVY := hS.1.trans_le hy
  have hr : residual S ≤ residual V := by
    exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) hS.1 hy) _
  have hV : PD V := ⟨hVY,hS.2.trans_le hr⟩
  have hdiag : diagnostic V = t := by dsimp [V,diagnostic]; ring
  refine ⟨V,hV,hdiag,?_,?_⟩
  · have hlog := log_le_log (div_pos hS.2 ha) (div_le_div_of_nonneg_right hr ha.le)
    have hside := oneSide_anti_y ha hS.1 hy
    unfold cost
    change (S.x-a)/2 - _ + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ a/2 by positivity), hside]
  · unfold value
    rw [hdiag]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) (diagnostic_pos hS) ht) _

/-- One comparison simultaneously handles moving dimensions, cost thresholds
and all auxiliary amplitudes. The right side uses the paper's original value. -/
theorem compare_split {a a' τ u e t : ℝ} {S : Gram} (hS : PD S)
    (hτ : 0 < τ) (ha' : 0 < a') (haa : a' ≤ a) (he : 0 < e)
    (hscale : a'/τ ≤ e) (hlevel : u ≤ e) (hacc : splitCost a a' S ≤ u)
    (hdiag : diagnostic S ≤ t) :
    value S ≤ e*fiberValue τ (max (2*τ) ((τ/a')*t)) := by
  let c := τ/a'
  let p := 1/(e*c)
  let Z := typical τ 0
  let T := scale c S
  have hc : 0 < c := div_pos hτ ha'
  have hec : 1 ≤ e*c := by
    have := (div_le_iff₀ hτ).mp hscale
    dsimp [c]
    rw [← mul_div_assoc,le_div_iff₀ ha']
    linarith
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := (div_le_one (mul_pos he hc)).2 hec
  have hp' : 0 ≤ 1-p := sub_nonneg.mpr hp1
  have hsum : p+(1-p)=1 := by ring
  have hT : PD T := scale_pd hS hc
  have hZ : PD Z := typical_pd hτ le_rfl
  have heq : c*a'=τ := by dsimp [c]; field_simp
  have hcost : cost τ T = c*cost a' S := heq ▸ scale_cost ha' hc hS
  have hm := mix_pd hT hZ hp.le hp' hsum
  have hcostM := cost_mix hτ hT hZ hp.le hp' hsum
  rw [hcost,(typical_cost hτ (B := 0) le_rfl : cost τ Z=0),mul_zero,add_zero] at hcostM
  have htarget : cost τ (mix p (1-p) T Z) ≤ 1 := by
    refine hcostM.trans ?_
    have hb := ((cost_le_split ha' haa hS).trans hacc).trans hlevel
    calc
      _ ≤ p*(c*e) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hc.le) hp.le
      _ = 1 := by dsimp [p]; field_simp
  let tmax := max (2*τ) (c*t)
  have htT : diagnostic T ≤ tmax := by
    rw [show diagnostic T = c*diagnostic S from scale_diag c S]
    exact (mul_le_mul_of_nonneg_left hdiag hc.le).trans (le_max_right _ _)
  have htZ : diagnostic Z ≤ tmax := by rw [show diagnostic Z=2*τ+0 from typical_diagnostic τ 0,add_zero]; exact le_max_left _ _
  have hmix : diagnostic (mix p (1-p) T Z) ≤ tmax := by
    rw [diag_mix]
    calc
      _ ≤ p*tmax+(1-p)*tmax := add_le_add (mul_le_mul_of_nonneg_left htT hp.le)
        (mul_le_mul_of_nonneg_left htZ hp')
      _ = _ := by ring
  obtain ⟨V,hV,hVt,hVc,hVv⟩ := extend_diagnostic hτ hm hmix
  have hval : value V ≤ fiberValue τ tmax :=
    le_csSup (attainable_bdd hτ tmax) ⟨V,hV,hVc.trans htarget,hVt,rfl⟩
  have hv := (value_mix hT hZ hp.le hp' hsum).trans (hVv.trans hval)
  have hpz := mul_nonneg hp' (value_pos hZ).le
  have hineq : p*(c*value S) ≤ fiberValue τ tmax := by
    rw [← scale_value hc hS]
    linarith only [hv,hpz]
  calc
    value S = e*(p*(c*value S)) := by dsimp [p]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hineq he.le

/-- Every level below the limiting profile has a positive definite witness at
which the profiled joint cost and the true nominal diagnostic cost are both strict. -/
theorem strict_witness {a B w : ℝ} (ha : 0 < a) (hb : 0 ≤ B) (hw : w < profile a B) :
    ∃ S : Gram, PD S ∧ w < value S ∧ cost a S < 1 ∧ Radial.rate a (B/2) (diagnostic S/2) < 1 := by
  let k := B/2
  let q := Radial.upperRadius a k 1
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hq := Radial.upper_gt_mean ha hk zero_lt_one
  have ht : 2*a ≤ 2*q := by dsimp [q]; linarith
  obtain ⟨v,hv,hwv⟩ := exists_lt_of_lt_csSup (attainable_nonempty ha ht) hw
  obtain ⟨S,hS,hI,htS,rfl⟩ := hv
  let Z := typical a B
  have hZ : PD Z := typical_pd ha hb
  obtain ⟨p,hp,hp1,hpval⟩ : ∃ p : ℝ, 0 < p ∧ p < 1 ∧ w < p*value S+(1-p)*value Z := by
    have hlin : Continuous (fun p : ℝ => p*value S+(1-p)*value Z) := by fun_prop
    have hgood : ∀ᶠ p in 𝓝 (1:ℝ), w < p*value S+(1-p)*value Z := by
      exact hlin.continuousAt.eventually (lt_mem_nhds (by simpa using hwv))
    have h : ∀ᶠ p in 𝓝[<] (1:ℝ), 0 < p ∧ p < 1 ∧ w < p*value S+(1-p)*value Z :=
      ((lt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds).and
        ((show ∀ᶠ p in 𝓝[<] (1:ℝ), p<1 from self_mem_nhdsWithin).and (hgood.filter_mono nhdsWithin_le_nhds))
    exact h.exists
  let q' := 1-p
  have hq' : 0 < q' := sub_pos.mpr hp1
  have he : p+q'=1 := by dsimp [q']; ring
  have hm := mix_pd hS hZ hp.le hq'.le he
  refine ⟨mix p q' S Z,hm,hpval.trans_le (value_mix hS hZ hp.le hq'.le he),?_,?_⟩
  · have h := cost_mix ha hS hZ hp.le hq'.le he
    rw [show cost a Z=0 from typical_cost ha hb,mul_zero,add_zero] at h
    linarith only [h,mul_le_mul_of_nonneg_left hI hp.le,hp1]
  · have h := Radial.rate_mix ha hk (x := q) (y := a+k)
      (by dsimp [q]; linarith) (by positivity) hp.le hq'.le he
    rw [show Radial.rate a k q=1 from Radial.upper_rate ha hk zero_lt_one,Radial.rate_mean ha hk] at h
    have hd : diagnostic (mix p q' S Z)/2 = p*q+q'*(a+k) := by
      rw [diag_mix,htS,show diagnostic Z=2*a+B from typical_diagnostic a B]
      dsimp [k,q]
      ring
    rw [hd]
    linarith

end
end ConfidenceBalls.OneSource
