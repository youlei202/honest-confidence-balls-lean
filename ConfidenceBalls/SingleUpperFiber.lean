module

public import ConfidenceBalls.SingleUpperMoments
public import ConfidenceBalls.SingleStability
public import ConfidenceBalls.Fiber
public import Mathlib.Algebra.Order.Star.Real

/-! A common affine center on each observed diagnostic fiber. Rounding the
diagnostic upwards preserves the confidence guarantee. -/

@[expose] public section

namespace ConfidenceBalls.SingleUpper

open MeasureTheory Set Real OneSource

noncomputable section

def allowed (a' a u t : ℝ) : Set OneSource.Gram :=
  {S | PD S ∧ jointCost a' a S ≤ u ∧ diagnostic S=t}

theorem finiteValue_eq (a' a u t : ℝ) :
    finiteValue a' a u t = sSup (value '' allowed a' a u t) := by
  unfold finiteValue
  apply congrArg sSup
  ext v
  constructor
  · rintro ⟨S,hs,hc,hd,rfl⟩
    exact ⟨S,⟨hs,hc,hd⟩,rfl⟩
  · rintro ⟨S,⟨hs,hc,hd⟩,rfl⟩
    exact ⟨S,hs,hc,hd,rfl⟩

private theorem mixed_positive {p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1)
    (hx : 0 < x) (hy : 0 < y) : 0 < p*x+q*y := by
  by_cases h : p=0
  · have h' : q=1 := by linarith
    simpa [h,h'] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hp (Ne.symm h)) hx) (mul_nonneg hq hy.le)

theorem jointCost_mix {a' a : ℝ} (ha' : 0 < a') (ha : 0 < a) {S T : OneSource.Gram}
    (hS : PD S) (hT : PD T) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) :
    jointCost a' a (mix p q S T) ≤ p*jointCost a' a S + q*jointCost a' a T := by
  have hr := residual_mix hS hT hp hq hpq
  have hm := mixed_positive hp hq hpq hS.2 hT.2
  have hlog := (strictConcaveOn_log_Ioi.concaveOn.2
    (show residual S/a' ∈ Ioi 0 from div_pos hS.2 ha')
    (show residual T/a' ∈ Ioi 0 from div_pos hT.2 ha') hp hq hpq)
  simp only [smul_eq_mul] at hlog
  rw [show p*(residual S/a')+q*(residual T/a') = (p*residual S+q*residual T)/a' by ring] at hlog
  have hlog' := hlog.trans (log_le_log (div_pos hm ha') (div_le_div_of_nonneg_right hr ha'.le))
  have hk := oneSide_mix ha hS.1 hT.1 hp hq hpq
  unfold jointCost mix
  dsimp only
  have hlin : (p*S.x+q*T.x-a')/2 = p*((S.x-a')/2)+q*((T.x-a')/2) := by
    linear_combination a'/2*hpq
  rw [hlin]
  unfold mix at hlog'
  linarith only [mul_le_mul_of_nonneg_left hlog' (show 0 ≤ a'/2 by positivity),hk]

theorem extend_joint {a a' : ℝ} (ha' : 0 < a') (ha : 0 < a) {S : OneSource.Gram}
    (hS : PD S) {t : ℝ} (ht : diagnostic S ≤ t) :
    ∃ V : OneSource.Gram, PD V ∧ diagnostic V=t ∧ jointCost a' a V ≤ jointCost a' a S ∧
      value S ≤ value V ∧ ∀ w, loss S w ≤ loss V w := by
  let V : OneSource.Gram := ⟨S.x,S.z,S.y+(t-diagnostic S)⟩
  have hy : S.y ≤ V.y := by dsimp [V]; linarith
  have hVY := hS.1.trans_le hy
  have hr : residual S ≤ residual V :=
    sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) hS.1 hy) _
  have hV : PD V := ⟨hVY,hS.2.trans_le hr⟩
  have hd : diagnostic V=t := by dsimp [V,diagnostic]; ring
  refine ⟨V,hV,hd,?_,?_,?_⟩
  · obtain ⟨q,hq,he⟩ := (oneSide_greatest ha hVY).1
    have hside := (oneSide_greatest ha hS.1).2 ⟨q,hq,rfl⟩
    have hy' : oneSide a V.y ≤ oneSide a S.y := by
      rw [← he]
      exact (by unfold Radial.tilt; linarith only [mul_le_mul_of_nonpos_left hy (show q ≤ 0 from hq)] :
        Radial.tilt a 0 V.y q ≤ Radial.tilt a 0 S.y q).trans hside
    have hlog := log_le_log (div_pos hS.2 ha') (div_le_div_of_nonneg_right hr ha'.le)
    unfold jointCost
    change (S.x-a')/2 - _ + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ a'/2 by positivity),hy']
  · unfold value
    rw [hd]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) (diagnostic_pos hS) ht) _
  · intro w
    unfold loss
    rw [hd]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ht (sq_nonneg w)) _

private def xCap (a' u : ℝ) := 4*(u-a'/2*log (1/2))

private theorem x_bound {a' a u t : ℝ} (ha' : 0 < a') (haa : a' ≤ a) {S : OneSource.Gram}
    (hS : S ∈ allowed a' a u t) : S.x ≤ xCap a' u := by
  have hS' := hS.1
  have hb := (cost_le_split ha' haa hS').trans hS.2.1
  have hrate := cost_penalty ha' hS'
  have hpos : 0 ≤ a'/2*(S.z^2/(S.x*S.y)) :=
    mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (mul_nonneg (x_pos hS').le hS'.1.le))
  have ht := Radial.tilt_le_rate ha' (k := 0) le_rfl (x_pos hS') (h := 1/4) (by norm_num)
  norm_num [Radial.tilt] at ht
  dsimp [xCap]
  linarith

theorem finite_bdd {a' a : ℝ} (ha' : 0 < a') (haa : a' ≤ a) (u t : ℝ) :
    BddAbove (value '' allowed a' a u t) := by
  refine ⟨xCap a' u,?_⟩
  rintro _ ⟨S,hS,rfl⟩
  exact (value_le_x hS.1).trans (x_bound ha' haa hS)

theorem finiteValue_nonneg {a' a : ℝ} (ha' : 0 < a') (haa : a' ≤ a) (u t : ℝ) :
    0 ≤ finiteValue a' a u t := by
  rw [finiteValue_eq]
  by_cases h : (allowed a' a u t).Nonempty
  · obtain ⟨S,hS⟩ := h
    exact (value_pos hS.1).le.trans (le_csSup (finite_bdd ha' haa u t) ⟨S,hS,rfl⟩)
  · simp [Set.not_nonempty_iff_eq_empty.mp h,Real.sSup_empty]

theorem finiteValue_mono {a' a : ℝ} (ha' : 0 < a') (haa : a' ≤ a) (u : ℝ) :
    Monotone (finiteValue a' a u) := by
  intro t t' htt'
  by_cases hn : (allowed a' a u t).Nonempty
  · rw [finiteValue_eq]
    refine csSup_le (hn.image _) ?_
    rintro _ ⟨S,hS,rfl⟩
    obtain ⟨V,hV,hd,hc,hval,_⟩ := extend_joint ha' (ha'.trans_le haa) hS.1
      (hS.2.2.le.trans htt')
    rw [finiteValue_eq]
    exact hval.trans (le_csSup (finite_bdd ha' haa u t') ⟨V,⟨hV,hc.trans hS.2.1,hd⟩,rfl⟩)
  · rw [finiteValue_eq,Set.not_nonempty_iff_eq_empty.mp hn,Set.image_empty,Real.sSup_empty]
    exact finiteValue_nonneg ha' haa _ _

private def point (S : OneSource.Gram) : Fiber.Point Unit := (S.x,fun _ => S.z-S.x)
private def diagMatrix (t : ℝ) : Matrix Unit Unit ℝ := Matrix.diagonal (fun _ => t)

private theorem loss_eq {S : OneSource.Gram} {t : ℝ} (hd : diagnostic S=t) (w : Unit → ℝ) :
    Fiber.loss (diagMatrix t) (point S) w = loss S (w ()) := by
  simp [Fiber.loss,ConfidenceBalls.Gram.loss,Matrix.mulVec,dotProduct,
    diagMatrix,point,loss,hd]
  ring

private theorem value_eq {S : OneSource.Gram} (hS : PD S) {t : ℝ} (hd : diagnostic S=t) :
    Fiber.value (diagMatrix t) (point S) = value S := by
  have hH : (diagMatrix t).PosDef :=
    Matrix.PosDef.diagonal (fun _ => hd ▸ diagnostic_pos hS)
  apply le_antisymm
  · have h := Fiber.lower hH (point S) (fun _ => weight S)
    rwa [loss_eq hd,loss_weight hS] at h
  · have h := value_le_loss hS (Fiber.center (diagMatrix t) (point S) ())
    rwa [← loss_eq hd,Fiber.attains hH] at h

private theorem fiber_bounded {a' a u t : ℝ} (ha' : 0 < a') (haa : a' ≤ a)
    (hn : (allowed a' a u t).Nonempty) : Bornology.IsBounded (point '' allowed a' a u t) := by
  let X := xCap a' u
  obtain ⟨Z,hZ⟩ := hn
  have hX : 0 < X := (x_pos hZ.1).trans_le (x_bound ha' haa hZ)
  have ht : 0 < t := hZ.2.2 ▸ diagnostic_pos hZ.1
  let M := X+X*t+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  apply isBounded_iff_forall_norm_le.2
  refine ⟨M,?_⟩
  rintro _ ⟨S,hS,rfl⟩
  have hx : S.x ≤ X := x_bound ha' haa hS
  have hvalue := value_pos hS.1
  unfold value at hvalue
  rw [hS.2.2] at hvalue
  have hz := (div_lt_iff₀ ht).mp (sub_pos.mp hvalue)
  have hz' : |S.z-S.x| ≤ X*t+1 := by
    have hh := mul_le_mul_of_nonneg_right hx ht.le
    have hsq : |S.z-S.x|^2=(S.x-S.z)^2 := by rw [sq_abs]; ring
    nlinarith only [hz,hh,hsq,sq_nonneg (|S.z-S.x|-1),mul_nonneg hX.le ht.le]
  change max ‖S.x‖ ‖(fun _ : Unit => S.z-S.x)‖ ≤ M
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg hM).2 (fun _ => ?_))
  · rw [Real.norm_eq_abs,abs_of_nonneg (x_pos hS.1).le]
    exact hx.trans (by dsimp [M]; linarith only [mul_nonneg hX.le ht.le])
  · change |S.z-S.x| ≤ M
    dsimp [M]
    linarith

private theorem fiber_convex {a' a u t : ℝ} (ha' : 0 < a') (haa : a' ≤ a) :
    Convex ℝ (point '' allowed a' a u t) := by
  rintro _ ⟨S,hS,rfl⟩ _ ⟨T,hT,rfl⟩ p q hp hq hpq
  have hm := jointCost_mix ha' (ha'.trans_le haa) hS.1 hT.1 hp hq hpq
  have hc : jointCost a' a (mix p q S T) ≤ u := calc
    _ ≤ _ := hm
    _ ≤ p*u+q*u := add_le_add (mul_le_mul_of_nonneg_left hS.2.1 hp) (mul_le_mul_of_nonneg_left hT.2.1 hq)
    _ = u := by rw [← add_mul,hpq,one_mul]
  have hd : diagnostic (mix p q S T) = t := by rw [diag_mix,hS.2.2,hT.2.2,← add_mul,hpq,one_mul]
  refine ⟨mix p q S T,⟨mix_pd hS.1 hT.1 hp hq hpq,hc,hd⟩,?_⟩
  apply Prod.ext
  · rfl
  · funext i
    change p*S.z+q*T.z-(p*S.x+q*T.x)=p*(S.z-S.x)+q*(T.z-T.x)
    ring

/-- At each diagnostic there is a *single* weight that covers every allowed
Gram simultaneously at the optimized scalar radius, even if the fiber is open. -/
theorem exists_weight {a' a : ℝ} (ha' : 0 < a') (haa : a' ≤ a) (u t : ℝ) :
    ∃ w : ℝ, ∀ S ∈ allowed a' a u t, loss S w ≤ finiteValue a' a u t := by
  by_cases hn : (allowed a' a u t).Nonempty
  · obtain ⟨Z,hZ⟩ := hn
    have hH : (diagMatrix t).PosDef :=
      Matrix.PosDef.diagonal (fun _ => hZ.2.2 ▸ diagnostic_pos hZ.1)
    have hne := (show (allowed a' a u t).Nonempty from ⟨Z,hZ⟩)
    obtain ⟨w,hw⟩ := (Fiber.minimax hH (hne.image point) (fiber_bounded ha' haa hne)).1
    rw [(fiber_convex ha' haa).convexHull_eq] at hw
    have heq : Fiber.value (diagMatrix t) '' (point '' allowed a' a u t) =
        value '' allowed a' a u t := by
      ext z
      constructor
      · rintro ⟨_,⟨S,hS,rfl⟩,rfl⟩
        exact ⟨S,hS,(value_eq hS.1 hS.2.2).symm⟩
      · rintro ⟨S,hS,rfl⟩
        exact ⟨point S,⟨S,hS,rfl⟩,value_eq hS.1 hS.2.2⟩
    rw [heq,← finiteValue_eq] at hw
    refine ⟨w (),fun S hS => ?_⟩
    simpa only [loss_eq hS.2.2] using hw (point S) ⟨S,hS,rfl⟩
  · exact ⟨0,fun S hS => (hn ⟨S,hS⟩).elim⟩

end
end ConfidenceBalls.SingleUpper
