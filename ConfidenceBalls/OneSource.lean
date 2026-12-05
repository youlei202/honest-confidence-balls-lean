module

public import ConfidenceBalls.Radial
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The two-study Gram, its profiled cost, and convexity on the full
positive definite cone. -/

@[expose] public section

namespace ConfidenceBalls.OneSource

open Real Set

structure Gram where
  x : ℝ
  z : ℝ
  y : ℝ

noncomputable section

def residual (S : Gram) : ℝ := S.x - S.z^2/S.y
def PD (S : Gram) : Prop := 0 < S.y ∧ 0 < residual S
def diagnostic (S : Gram) : ℝ := S.x + S.y - 2*S.z
def loss (S : Gram) (w : ℝ) : ℝ := S.x + 2*w*(S.z-S.x) + w^2*diagnostic S
def value (S : Gram) : ℝ := S.x - (S.x-S.z)^2/diagnostic S
def weight (S : Gram) : ℝ := (S.x-S.z)/diagnostic S

def oneSide (a y : ℝ) : ℝ := if y < a then (y-a-a*log (y/a))/2 else 0
def cost (a : ℝ) (S : Gram) : ℝ :=
  (S.x-a)/2 - a/2 * log (residual S/a) + oneSide a S.y

def mix (p q : ℝ) (S T : Gram) : Gram :=
  ⟨p*S.x+q*T.x, p*S.z+q*T.z, p*S.y+q*T.y⟩

theorem x_pos {S : Gram} (h : PD S) : 0 < S.x := by
  have he := h.2
  unfold residual at he
  linarith [div_nonneg (sq_nonneg S.z) h.1.le]

theorem diagnostic_pos {S : Gram} (h : PD S) : 0 < diagnostic S := by
  have he : diagnostic S = residual S + (S.y-S.z)^2/S.y := by
    unfold diagnostic residual
    field_simp [h.1.ne']
    ring
  rw [he]
  exact add_pos_of_pos_of_nonneg h.2 (div_nonneg (sq_nonneg _) h.1.le)

theorem completion {S : Gram} (h : PD S) (w : ℝ) :
    loss S w = value S + diagnostic S * (w-weight S)^2 := by
  unfold loss value weight
  field_simp [(diagnostic_pos h).ne']
  ring

theorem value_det {S : Gram} (h : PD S) :
    value S = (S.x*S.y-S.z^2)/diagnostic S := by
  unfold value
  field_simp [(diagnostic_pos h).ne']
  unfold diagnostic
  ring

theorem value_pos {S : Gram} (h : PD S) : 0 < value S := by
  rw [value_det h]
  apply div_pos _ (diagnostic_pos h)
  have he := h.2
  unfold residual at he
  have ht := (div_lt_iff₀ h.1).mp (sub_pos.mp he)
  linarith

theorem value_le_x {S : Gram} (h : PD S) : value S ≤ S.x :=
  sub_le_self _ (div_nonneg (sq_nonneg _) (diagnostic_pos h).le)

theorem value_le_loss {S : Gram} (h : PD S) (w : ℝ) : value S ≤ loss S w := by
  rw [completion h]
  exact le_add_of_nonneg_right (by positivity [diagnostic_pos h])

theorem loss_weight {S : Gram} (h : PD S) : loss S (weight S) = value S := by simp [completion h]

theorem oneSide_greatest {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    IsGreatest ((Radial.tilt a 0 y) '' Iic 0) (oneSide a y) := by
  by_cases h : y < a
  · have hv := div_pos hy ha
    have hr : Radial.radiusAt a 0 (y/a) = y := by unfold Radial.radiusAt; field_simp; ring
    have ht : Radial.optimalTilt (y/a) ≤ 0 := by
      unfold Radial.optimalTilt
      rw [inv_div]
      linarith [(one_lt_div hy).mpr h]
    have he := Radial.tilt_at_root (a := a) (k := 0) hv
    rw [hr, ← Radial.rate_at_root ha (k := 0) le_rfl hv, hr, Radial.central_rate ha hy] at he
    rw [oneSide, ite_eq_left h, ← Radial.central_rate ha hy]
    refine ⟨⟨_, ht, he.trans (Radial.central_rate ha hy).symm⟩, ?_⟩
    rintro _ ⟨t, ht', rfl⟩
    apply Radial.tilt_le_rate ha le_rfl hy
    change t ≤ 0 at ht'
    linarith
  · rw [oneSide, ite_eq_right h]
    refine ⟨⟨0, by simp, by simp [Radial.tilt]⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    change t ≤ 0 at ht
    have ha' := Radial.tilt_le_rate (k := 0) (w := a) (h := t) ha le_rfl ha (by linarith)
    rw [Radial.central_rate ha ha, div_self ha.ne', log_one] at ha'
    have hmul := mul_le_mul_of_nonpos_left (le_of_not_gt h) ht
    unfold Radial.tilt at ha' ⊢
    linarith

theorem oneSide_nonneg {a y : ℝ} (ha : 0 < a) (hy : 0 < y) : 0 ≤ oneSide a y := by
  simpa [Radial.tilt] using (oneSide_greatest ha hy).2 ⟨0, by simp, rfl⟩

theorem oneSide_mix {a y s p q : ℝ} (ha : 0 < a) (hy : 0 < y) (hs : 0 < s)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) :
    oneSide a (p*y+q*s) ≤ p*oneSide a y + q*oneSide a s := by
  have hm : 0 < p*y+q*s := by
    by_cases hz : p=0
    · have hq' : q=1 := by linarith
      simpa [hz,hq'] using hs
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hp (Ne.symm hz)) hy) (mul_nonneg hq hs.le)
  obtain ⟨t, ht, he⟩ := (oneSide_greatest ha hm).1
  rw [← he]
  calc
    _ = p*Radial.tilt a 0 y t + q*Radial.tilt a 0 s t := by
      unfold Radial.tilt
      linear_combination -(a/2*log (1-2*t)-0*t/(1-2*t))*hpq
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ((oneSide_greatest ha hy).2 ⟨t,ht,rfl⟩) hp)
      (mul_le_mul_of_nonneg_left ((oneSide_greatest ha hs).2 ⟨t,ht,rfl⟩) hq)

private theorem mixing_pos {p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1)
    (hx : 0 < x) (hy : 0 < y) : 0 < p*x+q*y := by
  by_cases h : p=0
  · have h' : q=1 := by linarith
    simpa [h,h'] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hp (Ne.symm h)) hx) (mul_nonneg hq hy.le)

private theorem residual_tangent {S : Gram} (hs : 0 < S.y) (v : ℝ) :
    residual S + (S.z-S.y*v)^2/S.y = S.x-2*v*S.z+v^2*S.y := by
  unfold residual
  field_simp
  ring

theorem residual_mix {S T : Gram} (hS : PD S) (hT : PD T) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) :
    p*residual S + q*residual T ≤ residual (mix p q S T) := by
  let M := mix p q S T
  have hM : 0 < M.y := mixing_pos hp hq hpq hS.1 hT.1
  let v := M.z / M.y
  have hz : M.z - M.y*v = 0 := by dsimp [v]; field_simp; ring
  have he := residual_tangent hM v
  rw [hz, zero_pow (by decide), zero_div, add_zero] at he
  have h : ∀ U : Gram, PD U → residual U ≤ U.x-2*v*U.z+v^2*U.y := by
    intro U hU
    rw [← residual_tangent hU.1]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hU.1.le)
  change _ ≤ residual M
  rw [he]
  change _ ≤ p*S.x+q*T.x-2*v*(p*S.z+q*T.z)+v^2*(p*S.y+q*T.y)
  linarith only [mul_le_mul_of_nonneg_left (h S hS) hp, mul_le_mul_of_nonneg_left (h T hT) hq]

theorem mix_pd {S T : Gram} (hS : PD S) (hT : PD T) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) : PD (mix p q S T) :=
  ⟨mixing_pos hp hq hpq hS.1 hT.1, (mixing_pos hp hq hpq hS.2 hT.2).trans_le (residual_mix hS hT hp hq hpq)⟩

theorem cost_mix {a : ℝ} (ha : 0 < a) {S T : Gram} (hS : PD S) (hT : PD T)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) :
    cost a (mix p q S T) ≤ p*cost a S+q*cost a T := by
  have hr := residual_mix hS hT hp hq hpq
  have hm := mixing_pos hp hq hpq hS.2 hT.2
  have hlog := (strictConcaveOn_log_Ioi.concaveOn.2
    (show residual S/a ∈ Ioi 0 from div_pos hS.2 ha)
    (show residual T/a ∈ Ioi 0 from div_pos hT.2 ha) hp hq hpq)
  simp only [smul_eq_mul] at hlog
  have he : p*(residual S/a)+q*(residual T/a) = (p*residual S+q*residual T)/a := by ring
  rw [he] at hlog
  have hlog' := hlog.trans (log_le_log (div_pos hm ha) (div_le_div_of_nonneg_right hr ha.le))
  have hk := oneSide_mix ha hS.1 hT.1 hp hq hpq
  unfold cost mix
  dsimp only
  have hlin : (p*S.x+q*T.x-a)/2 = p*((S.x-a)/2)+q*((T.x-a)/2) := by
    linear_combination a/2*hpq
  rw [hlin]
  unfold mix at hlog'
  linarith only [mul_le_mul_of_nonneg_left hlog' (show 0 ≤ a/2 by positivity), hk]

theorem diag_mix (S T : Gram) (p q : ℝ) :
    diagnostic (mix p q S T) = p*diagnostic S + q*diagnostic T := by
  unfold diagnostic mix
  dsimp
  ring

theorem value_mix {S T : Gram} (hS : PD S) (hT : PD T) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) :
    p*value S+q*value T ≤ value (mix p q S T) := by
  let w := weight (mix p q S T)
  have he := loss_weight (mix_pd hS hT hp hq hpq)
  rw [← he]
  change p*value S+q*value T ≤ loss (mix p q S T) w
  have he' : loss (mix p q S T) w = p*loss S w+q*loss T w := by
    unfold loss
    rw [diag_mix]
    unfold mix
    dsimp
    ring
  rw [he']
  exact add_le_add (mul_le_mul_of_nonneg_left (value_le_loss hS w) hp)
    (mul_le_mul_of_nonneg_left (value_le_loss hT w) hq)

end
end ConfidenceBalls.OneSource
