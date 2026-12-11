module

public import ConfidenceBalls.WorkedContactBox
public import ConfidenceBalls.WorkedTheorem
public import ConfidenceBalls.ContactJumpHeight
public import ConfidenceBalls.ContactJumpLiftWorked

/-!
# Kernel-checked strict lower bounds on the worked-design left-limit heights

At the exact contact diagnostic `H*` (guaranteed to exist by `Contact.point_spec`
and trapped inside `MicroBox f` by `LeftCert.micro_box`), we pair the existing
competing lift `Lift.joint H* (!f)` with an explicit nominal lift `nomS f H*`
(rational first row, the actual `H*` block) and evaluate their mixture at the
fixed trial weight `wSad f`. This certifies in the kernel that the two
left-limit heights strictly exceed `1.951545` (label 1, `f = true`) and
`2.021815` (label 2, `f = false`), and hence also exceed `1.95154` and
`2.02181`. Combined with the matching upper bounds in `WorkedLeftLimits`, this
determines both five-decimal roundings (`1.95155` and `2.02182`).
-/

@[expose] public section

namespace ConfidenceBalls.Worked

open Set Real Matrix Contact Contact.Diagnostic Contact.Peak Contact.Peak.Upper MultiFace
open ConfidenceBalls.Worked.LeftCert

noncomputable section

/-- Equivalence between the `labelValue` left-limit quantity of
`Contact.closed_left_limit`, the `closedCurve` value of `Contact.registry_left`,
and `Worked.mixed f (Diagnostic.contact f)` (definitionally
`Peak.Upper.shellValue f ((Diagnostic.contact f)^2)`). -/
theorem worked_left_limit_eq (f : Bool) :
    labelValue FactorIndex noise
        (twoFaces (Diagnostic.coord f) (Diagnostic.coord (!f)))
        (freeFace (Diagnostic.coord f)) 1
        (spike ((Diagnostic.contact f) ^ 2) (registry (Diagnostic.coord f))) =
      mixed f (Diagnostic.contact f) ∧
    closedCurve (diffCov study) 1
        (threshold study 1 (Diagnostic.coord f) (Diagnostic.coord (!f)))
        (Diagnostic.coord f) (Diagnostic.coord (!f)) =
      mixed f (Diagnostic.contact f) := by
  have h1 :
      labelValue FactorIndex noise
          (twoFaces (Diagnostic.coord f) (Diagnostic.coord (!f)))
          (freeFace (Diagnostic.coord f)) 1
          (spike ((Diagnostic.contact f) ^ 2) (registry (Diagnostic.coord f))) =
        closedCurve noise 1 ((Diagnostic.contact f) ^ 2)
          (Diagnostic.coord f) (Diagnostic.coord (!f)) := by
    rw [closedCurve]
    exact two_value_formula (0 : FactorIndex) noise_pos zero_lt_one (sq_nonneg _)
      (Diagnostic.coord f) (Diagnostic.coord (!f))
  have h2 :
      closedCurve noise 1 ((Diagnostic.contact f) ^ 2)
          (Diagnostic.coord f) (Diagnostic.coord (!f)) =
        mixed f (Diagnostic.contact f) :=
    closed_eq_mixed f (contact_pos f).le le_rfl
  refine ⟨h1.trans h2, ?_⟩
  rw [original_covariance, threshold_eq f]
  exact h2

namespace LeftCert

def s0 (f : Bool) : ℝ := if f then 299777463 / 100000000 else 7440331 / 2500000
def s1 (f : Bool) : ℝ := if f then -277320273 / 100000000 else 113174553 / 100000000
def s2 (f : Bool) : ℝ := if f then 30200871 / 25000000 else -59074127 / 20000000

def u0a (f : Bool) : ℝ := if f then 34405177 / 25000000 else 542184 / 390625
def u0b (f : Bool) : ℝ := if f then -123154367 / 100000000 else 37408081 / 25000000
def u0c (f : Bool) : ℝ := if f then 40471907 / 25000000 else -16642609 / 12500000

def u0 (f : Bool) : Fin 3 → ℝ := ![u0a f, u0b f, u0c f]

def pMix (f : Bool) : ℝ := if f then 997 / 2000 else 2529 / 5000

def wSad (f : Bool) : Fin 2 → ℝ := if f then
  ![2546333 / 5000000, 3770731 / 10000000]
  else
  ![1028727 / 2500000, 2324751 / 5000000]

/-- Parameterized nominal full Gram sharing diagnostic block `H.mat`. -/
def nomS (f : Bool) (H : Sym) : M3 := sym3 (s0 f) (s1 f) (s2 f) H.a H.b H.d

/-- Central Wishart matrix `nomT f H = nomS f H - u0 f (u0 f)ᵀ`. -/
def nomT (f : Bool) (H : Sym) : M3 :=
  sym3 (s0 f - u0a f * u0a f) (s1 f - u0a f * u0b f) (s2 f - u0a f * u0c f)
    (H.a - u0b f * u0b f) (H.b - u0b f * u0c f) (H.d - u0c f * u0c f)

theorem nomS_diag (f : Bool) (H : Sym) : diagnostic (nomS f H) = H.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem nomS_sub_nomT (f : Bool) (H : Sym) :
    nomS f H - nomT f H = vecMulVec (u0 f) (u0 f) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nomS, nomT, sym3, vecMulVec, u0] <;> ring

private theorem log_ratio_upper {d d0 : ℝ} (hd : 0 < d) (hd0 : 0 < d0) :
    -log (d / d0) ≤ -(d - d0) / d0 + (d - d0) ^ 2 / (d0 * d) := by
  have h := log_le_sub_one_of_pos (div_pos hd0 hd)
  rw [log_div hd0.ne' hd.ne'] at h
  rw [log_div hd.ne' hd0.ne']
  have heq : d0 / d - 1 = -(d - d0) / d0 + (d - d0) ^ 2 / (d0 * d) := by
    field_simp [hd.ne', hd0.ne']; ring
  linarith

private theorem nomT_isSymm (f : Bool) (H : Sym) : (nomT f H).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem nomT_det_expand (f : Bool) (H : Sym) :
    let T0 := nomT f (h0 f)
    let da := H.a - (h0 f).a
    let db := H.b - (h0 f).b
    let dd := H.d - (h0 f).d
    (nomT f H).det =
      T0.det +
        (T0 0 0 * T0 2 2 - T0 0 2 ^ 2) * da +
        2 * (T0 0 1 * T0 0 2 - T0 0 0 * T0 1 2) * db +
        (T0 0 0 * T0 1 1 - T0 0 1 ^ 2) * dd +
        T0 0 0 * (da * dd - db ^ 2) := by
  simp [nomT, sym3, Matrix.det_fin_three]
  ring

private theorem nomT_trace_expand (f : Bool) (H : Sym) :
    let T0 := nomT f (h0 f)
    let da := H.a - (h0 f).a
    let db := H.b - (h0 f).b
    let dd := H.d - (h0 f).d
    (G⁻¹ * nomT f H).trace =
      (G⁻¹ * T0).trace + (1600 / 191 : ℝ) * da - (400 / 191 : ℝ) * db + (980 / 191 : ℝ) * dd := by
  rw [precision_eq]
  norm_num [nomT, sym3, Peak.precision, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private theorem abs_mul_le_of_le {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg x).trans hx)

private theorem abs_sq_le_of_le {x a : ℝ} (hx : |x| ≤ a) : x ^ 2 ≤ a ^ 2 := by
  have ha : 0 ≤ a := (abs_nonneg x).trans hx
  nlinarith [sq_abs x, abs_nonneg x]

local macro "lower_norm" : tactic => `(tactic|
  norm_num [lowerLogN, h0, ea, eb, ed, s0, s1, s2, u0a, u0b, u0c, u0, pMix, wSad,
    nomT, nomS, sym3, vecMulVec, G, Peak.precision, Peak.clean,
    Matrix.det_fin_three, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_two, Finset.sum_range_succ, Nat.factorial_succ])

/-- For every `H ∈ MicroBox f`, the parameterized nominal lift `nomS f H` is
feasible on face `f`. -/
theorem nom_lift_feasible (f : Bool) {H : Sym} (hm : MicroBox f H) :
    closedFace f (nomS f H) := by
  obtain ⟨ha, hb, hd⟩ := hm
  let T0 := nomT f (h0 f)
  let da := H.a - (h0 f).a
  let db := H.b - (h0 f).b
  let dd := H.d - (h0 f).d
  have hda : |da| ≤ ea := ha
  have hdb : |db| ≤ eb := hb
  have hdd : |dd| ≤ ed := hd
  have hda' : -ea ≤ da ∧ da ≤ ea := abs_le.mp hda
  have ht00_pos : 0 < T0 0 0 := by dsimp only [T0]; cases f <;> lower_norm
  have hdet0_pos : 0 < T0.det := by dsimp only [T0]; cases f <;> lower_norm
  let ca := T0 0 0 * T0 2 2 - T0 0 2 ^ 2
  let cb := 2 * (T0 0 1 * T0 0 2 - T0 0 0 * T0 1 2)
  let cd := T0 0 0 * T0 1 1 - T0 0 1 ^ 2
  let dQuad : ℝ := T0 0 0 * (ea * ed + eb ^ 2)
  let dDetMax : ℝ := |ca| * ea + |cb| * eb + |cd| * ed + dQuad
  let detMin : ℝ := T0.det - dDetMax
  have hquad_abs : |T0 0 0 * (da * dd - db ^ 2)| ≤ dQuad := by
    rw [abs_mul, abs_of_pos ht00_pos]
    apply mul_le_mul_of_nonneg_left _ ht00_pos.le
    calc |da * dd - db ^ 2| ≤ |da * dd| + |db ^ 2| := abs_sub _ _
    _ ≤ ea * ed + eb ^ 2 := add_le_add (abs_mul_le_of_le hda hdd)
        (by rw [abs_of_nonneg (sq_nonneg db)]; exact abs_sq_le_of_le hdb)
  have hdet_eq : (nomT f H).det - T0.det =
      ca * da + cb * db + cd * dd + T0 0 0 * (da * dd - db ^ 2) := by
    have := nomT_det_expand f H
    dsimp only [T0, da, db, dd, ca, cb, cd] at this ⊢
    linarith only [this]
  have hddet_abs : |(nomT f H).det - T0.det| ≤ dDetMax := by
    rw [hdet_eq]
    have a1 := abs_add_le (ca * da + cb * db + cd * dd) (T0 0 0 * (da * dd - db ^ 2))
    have a2 := abs_add_le (ca * da + cb * db) (cd * dd)
    have a3 := abs_add_le (ca * da) (cb * db)
    have hc1 : |ca * da| ≤ |ca| * ea := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hda (abs_nonneg _)
    have hc2 : |cb * db| ≤ |cb| * eb := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdb (abs_nonneg _)
    have hc3 : |cd * dd| ≤ |cd| * ed := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdd (abs_nonneg _)
    dsimp only [dDetMax]
    linarith only [a1, a2, a3, hc1, hc2, hc3, hquad_abs]
  have hdetMin_pos : 0 < detMin := by
    dsimp only [detMin, dDetMax, dQuad, ca, cb, cd, T0]; cases f <;> lower_norm
  have hdetH_ge : detMin ≤ (nomT f H).det := by
    have := (abs_le.mp hddet_abs).1
    dsimp only [detMin]
    linarith only [this]
  have hdetH_pos : 0 < (nomT f H).det := hdetMin_pos.trans_le hdetH_ge
  have hT_pd : (nomT f H).PosDef := by
    apply pdThree _ (nomT_isSymm f H)
    · have : (nomT f H) 0 0 = T0 0 0 := rfl
      rw [this]; exact ht00_pos
    · have h2 : (nomT f H) 0 0 * (nomT f H) 1 1 - (nomT f H) 0 1 ^ 2 =
          (T0 0 0 * T0 1 1 - T0 0 1 ^ 2) + T0 0 0 * da := by
        simp [T0, da, nomT, sym3]; ring
      have hm2_lo : 0 < (T0 0 0 * T0 1 1 - T0 0 1 ^ 2) - T0 0 0 * ea := by
        dsimp only [T0]; cases f <;> lower_norm
      rw [h2]
      nlinarith only [hda'.1, ht00_pos, hm2_lo]
    · exact hdetH_pos
  have hdiff_psd : (nomS f H - nomT f H).PosSemidef := by
    rw [nomS_sub_nomT]
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (u0 f)
  refine ⟨nomT f H, hT_pd, hdiff_psd, ?_⟩
  have hGdet_pos : 0 < G.det := designPositive.2.det_pos
  have hlog_split : log ((nomT f H).det / G.det) =
      log (T0.det / G.det) + log ((nomT f H).det / T0.det) := by
    rw [← log_mul (div_pos hdet0_pos hGdet_pos).ne' (div_pos hdetH_pos hdet0_pos).ne']
    congr 1
    field_simp [hdet0_pos.ne', hGdet_pos.ne']
  have hlog0 : lowerLogN 6 (T0.det / G.det) ≤ log (T0.det / G.det) :=
    lowerLogN_le (by dsimp only [T0]; cases f <;> lower_norm) 6
  have hlog_rem := log_ratio_upper hdetH_pos hdet0_pos
  have hsq_bound : ((nomT f H).det - T0.det) ^ 2 / (T0.det * (nomT f H).det) ≤
      dDetMax ^ 2 / (T0.det * detMin) := by
    have hnum : ((nomT f H).det - T0.det) ^ 2 ≤ dDetMax ^ 2 := abs_sq_le_of_le hddet_abs
    have hden : T0.det * detMin ≤ T0.det * (nomT f H).det :=
      mul_le_mul_of_nonneg_left hdetH_ge hdet0_pos.le
    calc ((nomT f H).det - T0.det) ^ 2 / (T0.det * (nomT f H).det)
        ≤ dDetMax ^ 2 / (T0.det * (nomT f H).det) :=
          div_le_div_of_nonneg_right hnum (mul_pos hdet0_pos hdetH_pos).le
      _ ≤ dDetMax ^ 2 / (T0.det * detMin) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hdet0_pos hdetMin_pos) hden
  let gaEff : ℝ := 1600 / 191 - ca / T0.det
  let gbEff : ℝ := -(400 / 191) - cb / T0.det
  let gdEff : ℝ := 980 / 191 - cd / T0.det
  have hcomb :
      (G⁻¹ * nomT f H).trace - ((nomT f H).det - T0.det) / T0.det =
        (G⁻¹ * T0).trace + gaEff * da + gbEff * db + gdEff * dd -
          (T0 0 0 * (da * dd - db ^ 2)) / T0.det := by
    rw [nomT_trace_expand f H, hdet_eq]
    dsimp only [gaEff, gbEff, gdEff]
    field_simp [hdet0_pos.ne']
    ring
  have hlin_bound :
      gaEff * da + gbEff * db + gdEff * dd - (T0 0 0 * (da * dd - db ^ 2)) / T0.det ≤
        |gaEff| * ea + |gbEff| * eb + |gdEff| * ed + dQuad / T0.det := by
    have b1 : gaEff * da ≤ |gaEff| * ea :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hda (abs_nonneg _))
    have b2 : gbEff * db ≤ |gbEff| * eb :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdb (abs_nonneg _))
    have b3 : gdEff * dd ≤ |gdEff| * ed :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdd (abs_nonneg _))
    have b4 : -(T0 0 0 * (da * dd - db ^ 2) / T0.det) ≤ dQuad / T0.det := by
      have := (abs_le.mp hquad_abs).1
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith only [this]) hdet0_pos.le
    linarith only [b1, b2, b3, b4]
  have hpen_eq : ((Peak.clean (label f) G)⁻¹ * Peak.clean (label f) (nomS f H - nomT f H)).trace / 2 =
      ((Peak.clean (label f) G)⁻¹ * Peak.clean (label f) (vecMulVec (u0 f) (u0 f))).trace / 2 := by
    rw [nomS_sub_nomT]
  have hnum_check :
      ((G⁻¹ * T0).trace - 3 - lowerLogN 6 (T0.det / G.det) +
        |gaEff| * ea + |gbEff| * eb + |gdEff| * ed + dQuad / T0.det +
        dDetMax ^ 2 / (T0.det * detMin)) / 2 +
      ((Peak.clean (label f) G)⁻¹ * Peak.clean (label f) (vecMulVec (u0 f) (u0 f))).trace / 2 ≤ 1 := by
    rw [precision_eq]
    dsimp only [gaEff, gbEff, gdEff, detMin, dDetMax, dQuad, ca, cb, cd, T0]
    cases f
    · rw [show label false = 2 by rfl, clean2_inv, traceTwo]
      lower_norm
    · rw [show label true = 1 by rfl, clean1_inv, traceTwo]
      lower_norm
  unfold faceCost
  rw [hlog_split, hpen_eq]
  rw [neg_div] at hlog_rem
  linarith only [hlog0, hlog_rem, hsq_bound, hcomb, hlin_bound, hnum_check]

/-- Exact quadratic identity expressing `Fiber.value H.mat P` as the loss at an
arbitrary fixed weight vector `w` minus the squared Mahalanobis residual norm. -/
theorem fiber_value_eq_loss_sub_residual {H : Sym} (hp : H.Pos) (P : Fiber.Point (Fin 2))
    (w : Fin 2 → ℝ) :
    let r0 := P.2 0 + H.a * w 0 + H.b * w 1
    let r1 := P.2 1 + H.b * w 0 + H.d * w 1
    Fiber.value H.mat P =
      Fiber.loss H.mat P w - (H.d * r0 ^ 2 - 2 * H.b * r0 * r1 + H.a * r1 ^ 2) / H.det := by
  have hdet_ne : H.a * H.d - H.b ^ 2 ≠ 0 := hp.2.ne'
  have hinv : H.mat⁻¹ = (H.det)⁻¹ • !![H.d, -H.b; -H.b, H.a] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Sym.mat, Sym.det, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hdet_ne]; ring
    · ring
    · ring
    · field_simp [hdet_ne]; ring
  unfold Fiber.value Fiber.loss
  rw [hinv]
  simp only [Gram.loss, Matrix.smul_apply, smul_eq_mul, Sym.mat, Sym.det, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp [hdet_ne]
  ring

/-- Anchor coordinates of the competing lift `Lift.joint H k`, extracted directly
from `Lift.single_loss`. -/
private theorem joint_anchor_residual {H : Sym} (hp : H.Pos) (k : Bool) (hr : 1 < Lift.r H k)
    (w : Fin 2 → ℝ) :
    (anchor (Lift.joint H k)).2 0 + H.a * w 0 + H.b * w 1 =
      H.a * (w 0 - Lift.a₁ + Lift.ax H k) + H.b * (w 1 - Lift.a₂ + Lift.ay H k) ∧
    (anchor (Lift.joint H k)).2 1 + H.b * w 0 + H.d * w 1 =
      H.b * (w 0 - Lift.a₁ + Lift.ax H k) + H.d * (w 1 - Lift.a₂ + Lift.ay H k) := by
  have hdiff (v : Fin 2 → ℝ) :
      Fiber.loss H.mat (anchor (Lift.joint H k)) (w + v) -
        Fiber.loss H.mat (anchor (Lift.joint H k)) (w - v) =
      4 * (((anchor (Lift.joint H k)).2 0 + H.a * w 0 + H.b * w 1) * v 0 +
           ((anchor (Lift.joint H k)).2 1 + H.b * w 0 + H.d * w 1) * v 1) := by
    simp [Fiber.loss, Gram.loss, Sym.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have h1 := hdiff ![1, 0]
  rw [Lift.single_loss hp k hr, Lift.single_loss hp k hr] at h1
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, form] at h1
  have h2 := hdiff ![0, 1]
  rw [Lift.single_loss hp k hr, Lift.single_loss hp k hr] at h2
  simp only [Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, form] at h2
  constructor <;> linarith only [h1, h2]

private theorem form_perturbation_bound (H H0 : Sym) (x y x0 y0 dx dy X Y : ℝ)
    (ha : |H.a - H0.a| ≤ ea) (hb : |H.b - H0.b| ≤ eb) (hd : |H.d - H0.d| ≤ ed)
    (hx : |x - x0| ≤ dx) (hy : |y - y0| ≤ dy)
    (hX : |x| ≤ X) (hY : |y| ≤ Y) :
    |form H x y - form H0 x0 y0| ≤
      ea * X ^ 2 + 2 * eb * X * Y + ed * Y ^ 2 +
      dx * (|H0.a| * (X + |x0|) + |H0.b| * (Y + |y0|)) +
      dy * (|H0.b| * (X + |x0|) + |H0.d| * (Y + |y0|)) := by
  have hsplit : form H x y - form H0 x0 y0 =
      ((H.a - H0.a) * x ^ 2 + 2 * (H.b - H0.b) * x * y + (H.d - H0.d) * y ^ 2) +
      ((x - x0) * (H0.a * (x + x0) + H0.b * (y + y0)) +
       (y - y0) * (H0.b * (x + x0) + H0.d * (y + y0))) := by
    unfold form; ring
  have hX0 : 0 ≤ X := (abs_nonneg x).trans hX
  have h1 : |(H.a - H0.a) * x ^ 2| ≤ ea * X ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_mul ha (abs_sq_le_of_le hX) (sq_nonneg _) (by unfold ea; norm_num)
  have h2 : |2 * (H.b - H0.b) * x * y| ≤ 2 * eb * X * Y := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hxy : |x| * |y| ≤ X * Y := mul_le_mul hX hY (abs_nonneg _) hX0
    have h2b : 2 * |H.b - H0.b| ≤ 2 * eb := by linarith only [hb]
    have := mul_le_mul h2b hxy (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by unfold eb; norm_num)
    linarith only [this]
  have h3 : |(H.d - H0.d) * y ^ 2| ≤ ed * Y ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
    exact mul_le_mul hd (abs_sq_le_of_le hY) (sq_nonneg _) (by unfold ed; norm_num)
  have hsumx : |x + x0| ≤ X + |x0| := (abs_add_le x x0).trans (by linarith only [hX])
  have hsumy : |y + y0| ≤ Y + |y0| := (abs_add_le y y0).trans (by linarith only [hY])
  have h4 : |H0.a * (x + x0) + H0.b * (y + y0)| ≤
      |H0.a| * (X + |x0|) + |H0.b| * (Y + |y0|) := by
    calc |H0.a * (x + x0) + H0.b * (y + y0)|
        ≤ |H0.a * (x + x0)| + |H0.b * (y + y0)| := abs_add_le _ _
      _ = |H0.a| * |x + x0| + |H0.b| * |y + y0| := by rw [abs_mul, abs_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsumx (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hsumy (abs_nonneg _))
  have h5 : |H0.b * (x + x0) + H0.d * (y + y0)| ≤
      |H0.b| * (X + |x0|) + |H0.d| * (Y + |y0|) := by
    calc |H0.b * (x + x0) + H0.d * (y + y0)|
        ≤ |H0.b * (x + x0)| + |H0.d * (y + y0)| := abs_add_le _ _
      _ = |H0.b| * |x + x0| + |H0.d| * |y + y0| := by rw [abs_mul, abs_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsumx (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hsumy (abs_nonneg _))
  have h6 : |(x - x0) * (H0.a * (x + x0) + H0.b * (y + y0))| ≤
      dx * (|H0.a| * (X + |x0|) + |H0.b| * (Y + |y0|)) := abs_mul_le_of_le hx h4
  have h7 : |(y - y0) * (H0.b * (x + x0) + H0.d * (y + y0))| ≤
      dy * (|H0.b| * (X + |x0|) + |H0.d| * (Y + |y0|)) := abs_mul_le_of_le hy h5
  rw [hsplit]
  have a1 := abs_add_le ((H.a - H0.a) * x ^ 2 + 2 * (H.b - H0.b) * x * y + (H.d - H0.d) * y ^ 2)
    ((x - x0) * (H0.a * (x + x0) + H0.b * (y + y0)) + (y - y0) * (H0.b * (x + x0) + H0.d * (y + y0)))
  have a2 := abs_add_le ((H.a - H0.a) * x ^ 2 + 2 * (H.b - H0.b) * x * y) ((H.d - H0.d) * y ^ 2)
  have a3 := abs_add_le ((H.a - H0.a) * x ^ 2) (2 * (H.b - H0.b) * x * y)
  have a4 := abs_add_le ((x - x0) * (H0.a * (x + x0) + H0.b * (y + y0)))
    ((y - y0) * (H0.b * (x + x0) + H0.d * (y + y0)))
  linarith only [a1, a2, a3, a4, h1, h2, h3, h6, h7]

/-- On `MicroBox f`, `Lift.r H (!f) > 1` (needed for `Lift.lift_accept`) and the
mixture value of `nomS f H` and `Lift.joint H (!f)` strictly exceeds `1.951545`
(`f = true`) and `2.021815` (`f = false`). -/
theorem mix_value_lower_rounding (f : Bool) {H : Sym} (hp : H.Pos) (hm : MicroBox f H) :
    1 < Lift.r H (!f) ∧
    (if f then (1.951545 : ℝ) else 2.021815) <
      Fiber.value H.mat (pMix f • anchor (nomS f H) + (1 - pMix f) • anchor (Lift.joint H (!f))) := by
  obtain ⟨ha, hb, hd⟩ := hm
  let H0 := h0 f
  let cx := colX (!f)
  let cy := colY (!f)
  let cdg := colDiag (!f)
  let zc0 := Diagnostic.z H0 (!f)
  let dzc := cx ^ 2 * ea + 2 * |cx * cy| * eb + cy ^ 2 * ed
  have hzc_abs : |Diagnostic.z H (!f) - zc0| ≤ dzc := by
    have heq : Diagnostic.z H (!f) - zc0 =
        (H.a - H0.a) * cx ^ 2 + 2 * (H.b - H0.b) * (cx * cy) + (H.d - H0.d) * cy ^ 2 := by
      unfold zc0 Diagnostic.z form; ring
    rw [heq]
    have a1 := abs_add_le ((H.a - H0.a) * cx ^ 2 + 2 * (H.b - H0.b) * (cx * cy)) ((H.d - H0.d) * cy ^ 2)
    have a2 := abs_add_le ((H.a - H0.a) * cx ^ 2) (2 * (H.b - H0.b) * (cx * cy))
    have b1 : |(H.a - H0.a) * cx ^ 2| ≤ cx ^ 2 * ea := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg cx), mul_comm]
      exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    have b2 : |2 * (H.b - H0.b) * (cx * cy)| ≤ 2 * |cx * cy| * eb := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith only [hb, abs_nonneg (cx * cy)]
    have b3 : |(H.d - H0.d) * cy ^ 2| ≤ cy ^ 2 * ed := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg cy), mul_comm]
      exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
    dsimp only [dzc]
    linarith only [a1, a2, b1, b2, b3]
  have hzc_lo_gt : cdg < zc0 - dzc := by
    cases f <;> norm_num [cdg, zc0, dzc, cx, cy, H0, h0, ea, eb, ed, Diagnostic.z, form,
      colX, colY, colDiag, Diagnostic.precision]
  have hcdg_pos : 0 < cdg := by cases f <;> norm_num [cdg, colDiag, Diagnostic.precision]
  have hzc_lo_pos : 0 < zc0 - dzc := hcdg_pos.trans hzc_lo_gt
  have hzc_bounds : zc0 - dzc ≤ Diagnostic.z H (!f) ∧ Diagnostic.z H (!f) ≤ zc0 + dzc := by
    have := abs_le.mp hzc_abs; constructor <;> linarith only [this.1, this.2]
  have hr : 1 < Lift.r H (!f) := by
    unfold Lift.r
    exact (one_lt_div hcdg_pos).mpr (hzc_lo_gt.trans_le hzc_bounds.1)
  refine ⟨hr, ?_⟩
  let tc0 : ℝ := if f then 899143 / 4000000 else 1315819 / 5000000
  let dtc : ℝ := 1 / 50000000
  have hzc_pos : 0 < Diagnostic.z H (!f) := hzc_lo_pos.trans_le hzc_bounds.1
  have ht_eq : Lift.t H (!f) = 1 / cdg - 1 / Diagnostic.z H (!f) := by
    unfold Lift.t Lift.r
    change (Diagnostic.z H (!f) / cdg - 1) / Diagnostic.z H (!f) = _
    field_simp [hcdg_pos.ne', hzc_pos.ne']
  have htc_lo : tc0 - dtc ≤ 1 / cdg - 1 / (zc0 - dzc) := by
    cases f <;> norm_num [tc0, dtc, cdg, zc0, dzc, cx, cy, H0, h0, ea, eb, ed,
      Diagnostic.z, form, colX, colY, colDiag, Diagnostic.precision]
  have htc_hi : 1 / cdg - 1 / (zc0 + dzc) ≤ tc0 + dtc := by
    cases f <;> norm_num [tc0, dtc, cdg, zc0, dzc, cx, cy, H0, h0, ea, eb, ed,
      Diagnostic.z, form, colX, colY, colDiag, Diagnostic.precision]
  have ht_abs : |Lift.t H (!f) - tc0| ≤ dtc := by
    have hi1 : 1 / (zc0 + dzc) ≤ 1 / Diagnostic.z H (!f) := one_div_le_one_div_of_le hzc_pos hzc_bounds.2
    have hi2 : 1 / Diagnostic.z H (!f) ≤ 1 / (zc0 - dzc) := one_div_le_one_div_of_le hzc_lo_pos hzc_bounds.1
    rw [ht_eq]
    exact abs_le.mpr ⟨by linarith only [htc_lo, hi2], by linarith only [htc_hi, hi1]⟩
  let w := wSad f
  let P := pMix f • anchor (nomS f H) + (1 - pMix f) • anchor (Lift.joint H (!f))
  rw [fiber_value_eq_loss_sub_residual hp P w]
  have hloss_aff : Fiber.loss H.mat P w =
      pMix f * Fiber.loss H.mat (anchor (nomS f H)) w +
      (1 - pMix f) * Fiber.loss H.mat (anchor (Lift.joint H (!f))) w :=
    Fiber.loss_affine H.mat _ _ w (by ring)
  have hnom_loss : Fiber.loss H.mat (anchor (nomS f H)) w =
      s0 f + 2 * (s1 f * w 0 + s2 f * w 1) + form H (w 0) (w 1) := by
    simp [Fiber.loss, anchor, nomS, sym3, Gram.loss, Sym.mat, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, form]
    ring
  let lossNom0 := s0 f + 2 * (s1 f * w 0 + s2 f * w 1) + form H0 (w 0) (w 1)
  let dlossNom := (w 0) ^ 2 * ea + 2 * |w 0 * w 1| * eb + (w 1) ^ 2 * ed
  have hnom_ge : lossNom0 - dlossNom ≤ Fiber.loss H.mat (anchor (nomS f H)) w := by
    rw [hnom_loss]
    have hdiff : form H (w 0) (w 1) - form H0 (w 0) (w 1) =
        (H.a - H0.a) * (w 0) ^ 2 + 2 * (H.b - H0.b) * (w 0 * w 1) + (H.d - H0.d) * (w 1) ^ 2 := by
      unfold form; ring
    have b1 : |(H.a - H0.a) * (w 0) ^ 2| ≤ (w 0) ^ 2 * ea := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (w 0)), mul_comm]
      exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    have b2 : |2 * (H.b - H0.b) * (w 0 * w 1)| ≤ 2 * |w 0 * w 1| * eb := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith only [hb, abs_nonneg (w 0 * w 1)]
    have b3 : |(H.d - H0.d) * (w 1) ^ 2| ≤ (w 1) ^ 2 * ed := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (w 1)), mul_comm]
      exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
    have h1 := (abs_le.mp b1).1
    have h2 := (abs_le.mp b2).1
    have h3 := (abs_le.mp b3).1
    dsimp only [lossNom0, dlossNom]
    linarith only [hdiff, h1, h2, h3]
  let cc := Lift.coef (!f)
  let xj := w 0 - Lift.a₁ + Lift.ax H (!f)
  let yj := w 1 - Lift.a₂ + Lift.ay H (!f)
  let xj0 := w 0 - Lift.a₁ + cc * tc0 * cx
  let yj0 := w 1 - Lift.a₂ + cc * tc0 * cy
  let dxj := |cc * cx| * dtc
  let dyj := |cc * cy| * dtc
  let Xj := |xj0| + dxj
  let Yj := |yj0| + dyj
  have hxj_abs : |xj - xj0| ≤ dxj := by
    have heq : xj - xj0 = (cc * cx) * (Lift.t H (!f) - tc0) := by
      unfold xj xj0 Lift.ax cc cx; ring
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_left ht_abs (abs_nonneg _)
  have hyj_abs : |yj - yj0| ≤ dyj := by
    have heq : yj - yj0 = (cc * cy) * (Lift.t H (!f) - tc0) := by
      unfold yj yj0 Lift.ay cc cy; ring
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_left ht_abs (abs_nonneg _)
  have hXj : |xj| ≤ Xj := by
    have h1 := abs_add_le xj0 (xj - xj0)
    have h2 : xj0 + (xj - xj0) = xj := by ring
    rw [h2] at h1
    dsimp only [Xj]
    linarith only [h1, hxj_abs]
  have hYj : |yj| ≤ Yj := by
    have h1 := abs_add_le yj0 (yj - yj0)
    have h2 : yj0 + (yj - yj0) = yj := by ring
    rw [h2] at h1
    dsimp only [Yj]
    linarith only [h1, hyj_abs]
  have hform_j := form_perturbation_bound H H0 xj yj xj0 yj0 dxj dyj Xj Yj ha hb hd hxj_abs hyj_abs hXj hYj
  let lossJ0 := Lift.s + cc ^ 2 * tc0 + form H0 xj0 yj0
  let dlossJ := cc ^ 2 * dtc +
      ea * Xj ^ 2 + 2 * eb * Xj * Yj + ed * Yj ^ 2 +
      dxj * (|H0.a| * (Xj + |xj0|) + |H0.b| * (Yj + |yj0|)) +
      dyj * (|H0.b| * (Xj + |xj0|) + |H0.d| * (Yj + |yj0|))
  have hj_ge : lossJ0 - dlossJ ≤ Fiber.loss H.mat (anchor (Lift.joint H (!f))) w := by
    rw [Lift.single_loss hp (!f) hr w]
    have ht_lo : tc0 - dtc ≤ Lift.t H (!f) := by have := (abs_le.mp ht_abs).1; linarith only [this]
    have hf_lo : form H0 xj0 yj0 - (ea * Xj ^ 2 + 2 * eb * Xj * Yj + ed * Yj ^ 2 +
        dxj * (|H0.a| * (Xj + |xj0|) + |H0.b| * (Yj + |yj0|)) +
        dyj * (|H0.b| * (Xj + |xj0|) + |H0.d| * (Yj + |yj0|))) ≤ form H xj yj := by
      have := (abs_le.mp hform_j).1; linarith only [this]
    change _ ≤ Lift.s + cc ^ 2 * Lift.t H (!f) + form H xj yj
    dsimp only [lossJ0, dlossJ]
    nlinarith only [ht_lo, hf_lo, sq_nonneg cc]
  let r0 := P.2 0 + H.a * w 0 + H.b * w 1
  let r1 := P.2 1 + H.b * w 0 + H.d * w 1
  have hjoint_res := joint_anchor_residual hp (!f) hr w
  have hr0_eq : r0 = pMix f * (s1 f + H.a * w 0 + H.b * w 1) +
      (1 - pMix f) * (H.a * xj + H.b * yj) := by
    have hP0 : P.2 0 = pMix f * s1 f + (1 - pMix f) * (anchor (Lift.joint H (!f))).2 0 := rfl
    dsimp only [r0]
    rw [hP0]
    linear_combination (1 - pMix f) * hjoint_res.1
  have hr1_eq : r1 = pMix f * (s2 f + H.b * w 0 + H.d * w 1) +
      (1 - pMix f) * (H.b * xj + H.d * yj) := by
    have hP1 : P.2 1 = pMix f * s2 f + (1 - pMix f) * (anchor (Lift.joint H (!f))).2 1 := rfl
    dsimp only [r1]
    rw [hP1]
    linear_combination (1 - pMix f) * hjoint_res.2
  let r0_0 := pMix f * (s1 f + H0.a * w 0 + H0.b * w 1) + (1 - pMix f) * (H0.a * xj0 + H0.b * yj0)
  let r1_0 := pMix f * (s2 f + H0.b * w 0 + H0.d * w 1) + (1 - pMix f) * (H0.b * xj0 + H0.d * yj0)
  let dr0 := pMix f * (ea * |w 0| + eb * |w 1|) +
      (1 - pMix f) * (ea * Xj + |H0.a| * dxj + eb * Yj + |H0.b| * dyj)
  let dr1 := pMix f * (eb * |w 0| + ed * |w 1|) +
      (1 - pMix f) * (eb * Xj + |H0.b| * dxj + ed * Yj + |H0.d| * dyj)
  let R0Max := |r0_0| + dr0
  let R1Max := |r1_0| + dr1
  have hp0 : 0 ≤ pMix f := by cases f <;> norm_num [pMix]
  have hp1 : 0 ≤ 1 - pMix f := by cases f <;> norm_num [pMix]
  have hr0_abs : |r0| ≤ R0Max := by
    have hdiff : r0 - r0_0 =
        pMix f * ((H.a - H0.a) * w 0 + (H.b - H0.b) * w 1) +
        (1 - pMix f) * ((H.a - H0.a) * xj + H0.a * (xj - xj0) +
                        (H.b - H0.b) * yj + H0.b * (yj - yj0)) := by
      rw [hr0_eq]; dsimp only [r0_0]; ring
    have hb1 : |(H.a - H0.a) * w 0 + (H.b - H0.b) * w 1| ≤ ea * |w 0| + eb * |w 1| := by
      calc _ ≤ |(H.a - H0.a) * w 0| + |(H.b - H0.b) * w 1| := abs_add_le _ _
      _ = |H.a - H0.a| * |w 0| + |H.b - H0.b| * |w 1| := by rw [abs_mul, abs_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    have hb2 : |(H.a - H0.a) * xj + H0.a * (xj - xj0) + (H.b - H0.b) * yj + H0.b * (yj - yj0)| ≤
        ea * Xj + |H0.a| * dxj + eb * Yj + |H0.b| * dyj := by
      have a1 := abs_add_le ((H.a - H0.a) * xj + H0.a * (xj - xj0) + (H.b - H0.b) * yj) (H0.b * (yj - yj0))
      have a2 := abs_add_le ((H.a - H0.a) * xj + H0.a * (xj - xj0)) ((H.b - H0.b) * yj)
      have a3 := abs_add_le ((H.a - H0.a) * xj) (H0.a * (xj - xj0))
      have m1 := abs_mul_le_of_le ha hXj
      have m2 : |H0.a * (xj - xj0)| ≤ |H0.a| * dxj := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxj_abs (abs_nonneg _)
      have m3 := abs_mul_le_of_le hb hYj
      have m4 : |H0.b * (yj - yj0)| ≤ |H0.b| * dyj := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hyj_abs (abs_nonneg _)
      linarith only [a1, a2, a3, m1, m2, m3, m4]
    have hsub : |r0 - r0_0| ≤ dr0 := by
      rw [hdiff]
      have ha1 := abs_add_le (pMix f * ((H.a - H0.a) * w 0 + (H.b - H0.b) * w 1))
        ((1 - pMix f) * ((H.a - H0.a) * xj + H0.a * (xj - xj0) + (H.b - H0.b) * yj + H0.b * (yj - yj0)))
      rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hp1] at ha1
      have k1 := mul_le_mul_of_nonneg_left hb1 hp0
      have k2 := mul_le_mul_of_nonneg_left hb2 hp1
      dsimp only [dr0]
      linarith only [ha1, k1, k2]
    have htri := abs_add_le r0_0 (r0 - r0_0)
    have hring : r0_0 + (r0 - r0_0) = r0 := by ring
    rw [hring] at htri
    dsimp only [R0Max]
    linarith only [htri, hsub]
  have hr1_abs : |r1| ≤ R1Max := by
    have hdiff : r1 - r1_0 =
        pMix f * ((H.b - H0.b) * w 0 + (H.d - H0.d) * w 1) +
        (1 - pMix f) * ((H.b - H0.b) * xj + H0.b * (xj - xj0) +
                        (H.d - H0.d) * yj + H0.d * (yj - yj0)) := by
      rw [hr1_eq]; dsimp only [r1_0]; ring
    have hb1 : |(H.b - H0.b) * w 0 + (H.d - H0.d) * w 1| ≤ eb * |w 0| + ed * |w 1| := by
      calc _ ≤ |(H.b - H0.b) * w 0| + |(H.d - H0.d) * w 1| := abs_add_le _ _
      _ = |H.b - H0.b| * |w 0| + |H.d - H0.d| * |w 1| := by rw [abs_mul, abs_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
    have hb2 : |(H.b - H0.b) * xj + H0.b * (xj - xj0) + (H.d - H0.d) * yj + H0.d * (yj - yj0)| ≤
        eb * Xj + |H0.b| * dxj + ed * Yj + |H0.d| * dyj := by
      have a1 := abs_add_le ((H.b - H0.b) * xj + H0.b * (xj - xj0) + (H.d - H0.d) * yj) (H0.d * (yj - yj0))
      have a2 := abs_add_le ((H.b - H0.b) * xj + H0.b * (xj - xj0)) ((H.d - H0.d) * yj)
      have a3 := abs_add_le ((H.b - H0.b) * xj) (H0.b * (xj - xj0))
      have m1 := abs_mul_le_of_le hb hXj
      have m2 : |H0.b * (xj - xj0)| ≤ |H0.b| * dxj := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxj_abs (abs_nonneg _)
      have m3 := abs_mul_le_of_le hd hYj
      have m4 : |H0.d * (yj - yj0)| ≤ |H0.d| * dyj := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hyj_abs (abs_nonneg _)
      linarith only [a1, a2, a3, m1, m2, m3, m4]
    have hsub : |r1 - r1_0| ≤ dr1 := by
      rw [hdiff]
      have ha1 := abs_add_le (pMix f * ((H.b - H0.b) * w 0 + (H.d - H0.d) * w 1))
        ((1 - pMix f) * ((H.b - H0.b) * xj + H0.b * (xj - xj0) + (H.d - H0.d) * yj + H0.d * (yj - yj0)))
      rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hp1] at ha1
      have k1 := mul_le_mul_of_nonneg_left hb1 hp0
      have k2 := mul_le_mul_of_nonneg_left hb2 hp1
      dsimp only [dr1]
      linarith only [ha1, k1, k2]
    have htri := abs_add_le r1_0 (r1 - r1_0)
    have hring : r1_0 + (r1 - r1_0) = r1 := by ring
    rw [hring] at htri
    dsimp only [R1Max]
    linarith only [htri, hsub]
  have hR0_short : R0Max ≤ 1 / 2000 := by
    cases f <;> norm_num [R0Max, r0_0, dr0, Xj, Yj, xj0, yj0, dxj, dyj, tc0, dtc, cc, cx, cy,
      H0, h0, ea, eb, ed, s1, pMix, w, wSad, Lift.a₁, Lift.a₂, Lift.coef, colX, colY, Diagnostic.precision]
  have hR1_short : R1Max ≤ 1 / 2000 := by
    cases f <;> norm_num [R1Max, r1_0, dr1, Xj, Yj, xj0, yj0, dxj, dyj, tc0, dtc, cc, cx, cy,
      H0, h0, ea, eb, ed, s2, pMix, w, wSad, Lift.a₁, Lift.a₂, Lift.coef, colX, colY, Diagnostic.precision]
  have hr0_s : |r0| ≤ 1 / 2000 := hr0_abs.trans hR0_short
  have hr1_s : |r1| ≤ 1 / 2000 := hr1_abs.trans hR1_short
  have hdetH_lo : (8 : ℝ) ≤ H.det := by
    have hdeq : H.det - H0.det =
        H0.a * (H.d - H0.d) + H0.d * (H.a - H0.a) - 2 * H0.b * (H.b - H0.b) +
        (H.a - H0.a) * (H.d - H0.d) - (H.b - H0.b) ^ 2 := by
      unfold Sym.det; ring
    have m1 : |H0.a * (H.d - H0.d)| ≤ |H0.a| * ed := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    have m2 : |H0.d * (H.a - H0.a)| ≤ |H0.d| * ea := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    have m3 : |2 * H0.b * (H.b - H0.b)| ≤ 2 * |H0.b| * eb := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith only [hb, abs_nonneg H0.b]
    have m4 := abs_mul_le_of_le ha hd
    have m5 := abs_sq_le_of_le hb
    have h1 := (abs_le.mp m1).1
    have h2 := (abs_le.mp m2).1
    have h3 := (abs_le.mp m3).2
    have h4 := (abs_le.mp m4).1
    have h8 : (8 : ℝ) ≤ H0.det - (|H0.a| * ed + |H0.d| * ea + 2 * |H0.b| * eb + ea * ed + eb ^ 2) := by
      cases f <;> norm_num [H0, h0, Sym.det, ea, eb, ed]
    linarith only [hdeq, h1, h2, h3, h4, m5, h8]
  have hrem_le : (H.d * r0 ^ 2 - 2 * H.b * r0 * r1 + H.a * r1 ^ 2) / H.det ≤ 1 / 3000000 := by
    have hHa : H.a ≤ 4 := by
      have := (abs_le.mp ha).2
      have h0a : H0.a + ea ≤ 4 := by cases f <;> norm_num [H0, h0, ea]
      linarith only [this, h0a]
    have hHd : H.d ≤ 4 := by
      have := (abs_le.mp hd).2
      have h0d : H0.d + ed ≤ 4 := by cases f <;> norm_num [H0, h0, ed]
      linarith only [this, h0d]
    have hHb : |H.b| ≤ 1 := by
      have h1 := abs_add_le H0.b (H.b - H0.b)
      have h2 : H0.b + (H.b - H0.b) = H.b := by ring
      rw [h2] at h1
      have h0b : |H0.b| + eb ≤ 1 := by cases f <;> norm_num [H0, h0, eb]
      linarith only [h1, hb, h0b]
    have t1 : H.d * r0 ^ 2 ≤ 4 * (1 / 2000 : ℝ) ^ 2 :=
      mul_le_mul hHd (abs_sq_le_of_le hr0_s) (sq_nonneg _) (by norm_num)
    have t3 : H.a * r1 ^ 2 ≤ 4 * (1 / 2000 : ℝ) ^ 2 :=
      mul_le_mul hHa (abs_sq_le_of_le hr1_s) (sq_nonneg _) (by norm_num)
    have t2 : -2 * H.b * r0 * r1 ≤ 2 * (1 / 2000 : ℝ) ^ 2 := by
      have habs : |-2 * H.b * r0 * r1| ≤ 2 * (1 / 2000 : ℝ) ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h34 : |r0| * |r1| ≤ (1 / 2000 : ℝ) ^ 2 := by
          have := mul_le_mul hr0_s hr1_s (abs_nonneg _) (by norm_num)
          linarith only [this]
        have h12 : 2 * |H.b| ≤ 2 := by linarith only [hHb]
        have := mul_le_mul h12 h34 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
        linarith only [this]
      exact (le_abs_self _).trans habs
    have hnum : H.d * r0 ^ 2 - 2 * H.b * r0 * r1 + H.a * r1 ^ 2 ≤ 10 * (1 / 2000 : ℝ) ^ 2 := by
      linarith only [t1, t2, t3]
    calc (H.d * r0 ^ 2 - 2 * H.b * r0 * r1 + H.a * r1 ^ 2) / H.det
        ≤ (10 * (1 / 2000 : ℝ) ^ 2) / H.det := div_le_div_of_nonneg_right hnum hp.2.le
      _ ≤ (10 * (1 / 2000 : ℝ) ^ 2) / 8 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hdetH_lo
      _ ≤ 1 / 3000000 := by norm_num
  have hfinal : (if f then (1.951545 : ℝ) else 2.021815) <
      pMix f * (lossNom0 - dlossNom) + (1 - pMix f) * (lossJ0 - dlossJ) - 1 / 3000000 := by
    cases f <;>
      norm_num [lossNom0, dlossNom, lossJ0, dlossJ, Xj, Yj, xj0, yj0, dxj, dyj, tc0, dtc,
        cc, cx, cy, H0, h0, ea, eb, ed, s0, s1, s2, pMix, w, wSad, Lift.s, Lift.a₁, Lift.a₂,
        Lift.coef, form, colX, colY, Diagnostic.precision]
  rw [hloss_aff]
  have hmix_ge : pMix f * (lossNom0 - dlossNom) + (1 - pMix f) * (lossJ0 - dlossJ) ≤
      pMix f * Fiber.loss H.mat (anchor (nomS f H)) w +
      (1 - pMix f) * Fiber.loss H.mat (anchor (Lift.joint H (!f))) w :=
    add_le_add (mul_le_mul_of_nonneg_left hnom_ge hp0) (mul_le_mul_of_nonneg_left hj_ge hp1)
  linarith only [hfinal, hmix_ge, hrem_le]

/-- On `MicroBox f`, `Lift.r H (!f) > 1` (needed for `Lift.lift_accept`) and the
mixture value of `nomS f H` and `Lift.joint H (!f)` strictly exceeds `1.95154`
(`f = true`) and `2.02181` (`f = false`). -/
theorem mix_value_lower (f : Bool) {H : Sym} (hp : H.Pos) (hm : MicroBox f H) :
    1 < Lift.r H (!f) ∧
    (if f then (1.95154 : ℝ) else 2.02181) <
      Fiber.value H.mat (pMix f • anchor (nomS f H) + (1 - pMix f) • anchor (Lift.joint H (!f))) := by
  obtain ⟨hr, hval⟩ := mix_value_lower_rounding f hp hm
  refine ⟨hr, lt_trans ?_ hval⟩
  cases f <;> norm_num

end LeftCert

/-- **Strict lower bounds (five-decimal rounding).** The left limits at contact
of the worked-design minimax curves strictly exceed `1.951545` (label 1,
`f = true`) and `2.021815` (label 2, `f = false`). -/
theorem worked_left_limit_lower_rounding :
    (1.951545 : ℝ) < mixed true (Diagnostic.contact true) ∧
    (2.021815 : ℝ) < mixed false (Diagnostic.contact false) := by
  have hlabel (f : Bool) : (if f then (1.951545 : ℝ) else 2.021815) < mixed f (Diagnostic.contact f) := by
    let D := MultiFace.diag noise
    let b := squaredContact 1 D (Diagnostic.coord f) (Diagnostic.coord (!f))
    let M := Contact.point 1 D (Diagnostic.coord f) (Diagnostic.coord (!f))
    have hd : D = Peak.C := numbered_diag _
    have hs := point_spec (noise_pos.submatrix (Option.some_injective (Fin 2))) zero_lt_one
      (Diagnostic.coord f) (Diagnostic.coord (!f)) (Diagnostic.coord_ne f)
    obtain ⟨H, hp, hm⟩ := matrixCoversAll hs.1
    change H.mat = M at hm
    have hn : rankRate (Fin 2) 1 D (registry (Diagnostic.coord f)) b M ≤ 1 := hs.2.2.1
    have hc : freeRate (Fin 2) 1 D (registry (Diagnostic.coord (!f))) M ≤ 1 := hs.2.2.2
    rw [← hm, hd, Diagnostic.nominal_gaussian (0 : Fin 2) hp f (show 0 ≤ b from hs.2.1)] at hn
    rw [← hm, hd, Diagnostic.competing_gaussian (0 : Fin 2) hp (!f)] at hc
    have he : b = (Diagnostic.contact f) ^ 2 := by dsimp only [b]; rw [hd, Diagnostic.matrix_contact]
    rw [he] at hn
    have hbox := micro_box f hp (tight_contact_lower f) hn hc
    obtain ⟨hr, hval⟩ := mix_value_lower_rounding f hp hbox
    have hnom_face : closedFace f (nomS f H) := nom_lift_feasible f hbox
    have hcomp_face : closedFace (!f) (Lift.joint H (!f)) := Lift.lift_accept hp (!f) hr hc
    have hdiag_nom : diagnostic (nomS f H) = H.mat := nomS_diag f H
    have hdiag_comp : diagnostic (Lift.joint H (!f)) = H.mat := Lift.joint_diag H (!f)
    have hnom_cost : Peak.nominalCost H.mat (Diagnostic.coord f) ((Diagnostic.contact f) ^ 2) ≤ 1 := by
      rwa [← Diagnostic.nominalAgrees]
    have hp_mem : pMix f ∈ Icc (0 : ℝ) 1 := by cases f <;> constructor <;> norm_num [pMix]
    have hmem : Fiber.value H.mat (pMix f • anchor (nomS f H) + (1 - pMix f) • anchor (Lift.joint H (!f))) ∈
        Peak.Upper.mixedValues (fun K => Peak.nominalCost K (Diagnostic.coord f) ((Diagnostic.contact f) ^ 2) ≤ 1) := by
      cases f
      · refine ⟨Lift.joint H true, nomS false H, 1 - pMix false, hcomp_face, hnom_face,
          hdiag_comp.trans hdiag_nom.symm, hdiag_comp ▸ hnom_cost,
          ⟨by linarith [hp_mem.2], by linarith [hp_mem.1]⟩, ?_⟩
        simpa only [Bool.not_false, show 1 - (1 - pMix false) = pMix false by ring, add_comm] using
          congrArg (fun K => Fiber.value K _) hdiag_comp.symm
      · refine ⟨nomS true H, Lift.joint H false, pMix true, hnom_face, hcomp_face,
          hdiag_nom.trans hdiag_comp.symm, hdiag_nom ▸ hnom_cost, hp_mem, ?_⟩
        simpa only [Bool.not_true] using congrArg (fun K => Fiber.value K _) hdiag_nom.symm
    exact hval.trans_le (le_csSup (Peak.Upper.mixed_bounded _) hmem)
  exact ⟨hlabel true, hlabel false⟩

/-- **Strict lower bounds.** The left limits at contact of
the worked-design minimax curves strictly exceed `1.95154` (label 1, `f = true`)
and `2.02181` (label 2, `f = false`). -/
theorem worked_left_limit_lower :
    (1.95154 : ℝ) < mixed true (Diagnostic.contact true) ∧
    (2.02181 : ℝ) < mixed false (Diagnostic.contact false) :=
  ⟨lt_trans (by norm_num) worked_left_limit_lower_rounding.1,
   lt_trans (by norm_num) worked_left_limit_lower_rounding.2⟩

/-- Same strict lower bounds stated directly for the `labelValue` left-limit
expression of `Contact.closed_left_limit`. -/
theorem worked_left_limit_labelValue_lower :
    (1.95154 : ℝ) <
      labelValue FactorIndex noise
        (twoFaces (Diagnostic.coord true) (Diagnostic.coord false))
        (freeFace (Diagnostic.coord true)) 1
        (spike ((Diagnostic.contact true) ^ 2) (registry (Diagnostic.coord true))) ∧
    (2.02181 : ℝ) <
      labelValue FactorIndex noise
        (twoFaces (Diagnostic.coord false) (Diagnostic.coord true))
        (freeFace (Diagnostic.coord false)) 1
        (spike ((Diagnostic.contact false) ^ 2) (registry (Diagnostic.coord false))) := by
  have h1 := (worked_left_limit_eq true).1
  have h2 := (worked_left_limit_eq false).1
  simp only [Bool.not_true, Bool.not_false] at h1 h2
  rw [h1, h2]
  exact worked_left_limit_lower

end
end ConfidenceBalls.Worked
