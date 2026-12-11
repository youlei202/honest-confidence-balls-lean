module

public import ConfidenceBalls.WorkedLeftLower
public import ConfidenceBalls.GaussianLabelRank

/-!
# Kernel-checked two-sided enclosures on the worked-design left-limit heights

Combining `WorkedLeftLower` (strict lower bounds `> 1.951545` and `> 2.021815`)
with single-weight dual upper certificates at `wSad f` (one `Peak.Upper.faceDual`
matrix on each face, plus `Diagnostic.directionalSupport` at `tightW0 f` on the
competing face and `LeftCert.micro_box` for the `H`-perturbation), we
certify the strict two-sided five-decimal rounding enclosures

    1.951545 < M₁ < 1.951555    (label 1, `f = true`, rounds to `1.95155`),
    2.021815 < M₂ < 2.021825    (label 2, `f = false`, rounds to `2.02182`),

as well as the coarser enclosures `(1.95154, 1.95156)` and `(2.02181, 2.02183)`,
for both `Worked.mixed f (Diagnostic.contact f)` and the `labelValue` left-limit
quantity of `Contact.closed_left_limit`.
-/

@[expose] public section

namespace ConfidenceBalls.Worked

open Set Real Matrix Contact Contact.Diagnostic Contact.Peak Contact.Peak.Upper MultiFace
open ConfidenceBalls.Worked.LeftCert

noncomputable section

namespace LeftCert

private theorem competing_le_one_of_closedFace (g : Bool) {S : M3} (hs : closedFace g S)
    {H : Sym} (hp : H.Pos) (hd : diagnostic S = H.mat) :
    competing H g ≤ 1 := by
  have hj := (numbered_face g S).mpr hs
  have hfr := (Contact.slice_projection noise_pos zero_lt_one (Diagnostic.coord g)
    (positiveMatrix hp)).mp ⟨numbered S, hj, (numbered_diag S).trans hd⟩
  rw [show MultiFace.diag noise = Peak.C from numbered_diag _,
    Diagnostic.competing_gaussian (0 : Fin 2) hp g] at hfr
  exact hfr

private def wSad0 (f : Bool) : ℝ := if f then 2546333 / 5000000 else 1028727 / 2500000
private def wSad1 (f : Bool) : ℝ := if f then 3770731 / 10000000 else 2324751 / 5000000

private theorem wSad_eq (f : Bool) : wSad f = ![wSad0 f, wSad1 f] := by
  cases f <;> rfl

private def lamNom (f : Bool) : ℝ := if f then 69203 / 50000 else 8287 / 5000
private def cNomA (f : Bool) : ℝ := if f then -1310179 / 5000000 else 3759559 / 10000000
private def cNomB (f : Bool) : ℝ := if f then -181883 / 5000000 else -54301 / 10000000
private def cNomD (f : Bool) : ℝ := if f then 1444877 / 5000000 else -783911 / 2500000
private def yQNom (f : Bool) : ℝ := if f then 174360875989 / 1000000000000 else 169832204111 / 1000000000000

private def uNom (f : Bool) : M3 :=
  sym3 (1 / lamNom f) (wSad0 f / lamNom f) (wSad1 f / lamNom f)
    ((wSad0 f ^ 2 - cNomA f) / lamNom f)
    ((wSad0 f * wSad1 f - cNomB f) / lamNom f)
    ((wSad1 f ^ 2 - cNomD f) / lamNom f)

private def lamComp : ℝ := 3000000
private def muComp : ℝ := lamComp / tightDualRatio
private def cCompA (f : Bool) : ℝ := if f then 62235287 / 100000000 else -19313111 / 100000000
private def cCompB (f : Bool) : ℝ := if f then -14388871 / 50000000 else -23271271 / 100000000
private def cCompD (f : Bool) : ℝ := if f then -202611 / 1250000 else 67316189 / 100000000
private def yQComp (f : Bool) : ℝ := if f then 13280393650419 / 100000000000000 else 1660047025061 / 12500000000000

private def dW0A (f : Bool) : ℝ := (muComp / 2) * (Diagnostic.precision.a - (tightW0 f).a)
private def dW0B (f : Bool) : ℝ := (muComp / 2) * (Diagnostic.precision.b - (tightW0 f).b)
private def dW0D (f : Bool) : ℝ := (muComp / 2) * (Diagnostic.precision.d - (tightW0 f).d)

private def uComp (f : Bool) : M3 :=
  sym3 (1 / lamComp) (wSad0 f / lamComp) (wSad1 f / lamComp)
    ((wSad0 f ^ 2 - dW0A f - cCompA f) / lamComp)
    ((wSad0 f * wSad1 f - dW0B f - cCompB f) / lamComp)
    ((wSad1 f ^ 2 - dW0D f - cCompD f) / lamComp)

def capTarget (f : Bool) : ℝ := if f then 1.951552 else 2.0218248

local macro "upper_norm" : tactic => `(tactic|
  norm_num [lowerLogN, h0, ea, eb, ed, tightB, tightDualRatio, tightNormal, tightShifted, tightW0,
    wSad0, wSad1, lamNom, cNomA, cNomB, cNomD, yQNom, uNom,
    lamComp, muComp, cCompA, cCompB, cCompD, yQComp, dW0A, dW0B, dW0D, uComp, capTarget,
    P, cleanDen, cleanCode, Six.mat, G, Peak.precision, sym3,
    Diagnostic.slope, invForm, form, Sym.adj, Sym.det, covariance, Diagnostic.precision,
    colX, colY, colDiag, Matrix.det_fin_three, Finset.sum_range_succ, Nat.factorial_succ])

private theorem linear_box_upper {H H0 : Sym} (hm : |H.a - H0.a| ≤ ea ∧ |H.b - H0.b| ≤ eb ∧ |H.d - H0.d| ≤ ed)
    (ca cb cd : ℝ) :
    ca * H.a + 2 * cb * H.b + cd * H.d ≤
      ca * H0.a + 2 * cb * H0.b + cd * H0.d + |ca| * ea + 2 * |cb| * eb + |cd| * ed := by
  have h1 : ca * (H.a - H0.a) ≤ |ca| * ea :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm.1 (abs_nonneg _))
  have h2 : cb * (H.b - H0.b) ≤ |cb| * eb :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm.2.1 (abs_nonneg _))
  have h3 : cd * (H.d - H0.d) ≤ |cd| * ed :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm.2.2 (abs_nonneg _))
  linarith only [h1, h2, h3]

private theorem uNom_score_eq (f : Bool) {S : M3} (hs : S.IsSymm) {H : Sym}
    (hd : diagnostic S = H.mat) :
    lamNom f * (uNom f * S).trace + (cNomA f * H.a + 2 * cNomB f * H.b + cNomD f * H.d) =
      Fiber.loss H.mat (anchor S) (wSad f) := by
  have swap (a b : Fin 3) : S b a = S a b := congrFun (congrFun hs a) b
  have h11 : S 1 1 = H.a := congrFun (congrFun hd 0) 0
  have h12 : S 1 2 = H.b := congrFun (congrFun hd 0) 1
  have h22 : S 2 2 = H.d := congrFun (congrFun hd 1) 1
  have hlam : lamNom f ≠ 0 := by cases f <;> upper_norm
  rw [wSad_eq]
  norm_num [uNom, sym3, Fiber.loss, anchor, Gram.loss, Sym.mat, Matrix.trace, Matrix.mul_apply,
    Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    swap 0 1, swap 0 2, swap 1 2, h11, h12, h22]
  field_simp [hlam]
  ring

private theorem uComp_score_eq (f : Bool) {V : M3} (hv : V.IsSymm) {H : Sym}
    (hd : diagnostic V = H.mat) :
    lamComp * (uComp f * V).trace +
      muComp * ((pairing Diagnostic.precision H - pairing (tightW0 f) H) / 2) +
      (cCompA f * H.a + 2 * cCompB f * H.b + cCompD f * H.d) =
      Fiber.loss H.mat (anchor V) (wSad f) := by
  have swap (a b : Fin 3) : V b a = V a b := congrFun (congrFun hv a) b
  have h11 : V 1 1 = H.a := congrFun (congrFun hd 0) 0
  have h12 : V 1 2 = H.b := congrFun (congrFun hd 0) 1
  have h22 : V 2 2 = H.d := congrFun (congrFun hd 1) 1
  have hlam : lamComp ≠ 0 := by upper_norm
  rw [wSad_eq]
  norm_num [uComp, dW0A, dW0B, dW0D, pairing, sym3, Fiber.loss, anchor, Gram.loss, Sym.mat,
    Matrix.trace, Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_two, swap 0 1, swap 0 2, swap 1 2, h11, h12, h22]
  field_simp [hlam]
  ring

/-- Dual upper bound on the nominal face `f` at the fixed trial weight `wSad f`. -/
theorem nom_face_upper (f : Bool) {S : M3} (hs : closedFace f S) {H : Sym}
    (hd : diagnostic S = H.mat) (hm : MicroBox f H) :
    Fiber.loss H.mat (anchor S) (wSad f) ≤ capTarget f := by
  obtain ⟨T, hT, hR, hcost⟩ := hs
  have hS_sym : S.IsSymm := (closedFacePositive ⟨T, hT, hR, hcost⟩).isHermitian.isSymm
  have hP_pd : (P f - uNom f).PosDef := by
    apply pdThree
    · ext i j; cases f <;> fin_cases i <;> fin_cases j <;> rfl
    all_goals cases f <;> upper_norm
  have hQ_pd : (G⁻¹ - (2 : ℝ) • uNom f).PosDef := by
    rw [precision_eq]
    apply pdThree
    · ext i j; cases f <;> fin_cases i <;> fin_cases j <;> rfl
    all_goals cases f <;> upper_norm
  have hlam : 0 ≤ lamNom f := by cases f <;> upper_norm
  unfold faceCost at hcost
  rw [← penalty_eq] at hcost
  have hdual := faceDual (lam := lamNom f) (e := 0) hT hR hP_pd.posSemidef hQ_pd hlam le_rfl
    (le_rfl : S.trace ≤ S.trace) hcost
  simp only [zero_mul, add_zero] at hdual
  have hlog : -yQNom f ≤ log (G.det * (G⁻¹ - (2 : ℝ) • uNom f).det) := by
    rw [precision_eq]
    apply log_neg_of_exp_series (by cases f <;> upper_norm) (by cases f <;> upper_norm) 12
    cases f <;> upper_norm
  have hbox := linear_box_upper hm (cNomA f) (cNomB f) (cNomD f)
  have hnum : lamNom f * (1 + yQNom f / 2) +
      (cNomA f * (h0 f).a + 2 * cNomB f * (h0 f).b + cNomD f * (h0 f).d +
       |cNomA f| * ea + 2 * |cNomB f| * eb + |cNomD f| * ed) ≤ capTarget f := by
    cases f <;> upper_norm
  rw [← uNom_score_eq f hS_sym hd]
  have hmul : lamNom f * (1 - log (G.det * (G⁻¹ - (2 : ℝ) • uNom f).det) / 2) ≤
      lamNom f * (1 + yQNom f / 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hlog]) hlam
  linarith only [hdual, hmul, hbox, hnum]

/-- Dual upper bound on the competing face `!f` at the fixed trial weight `wSad f`,
combining `Peak.Upper.faceDual`, `Diagnostic.directionalSupport` at `tightW0 f`,
and `MicroBox f`. -/
theorem comp_face_upper (f : Bool) {V : M3} (hv : closedFace (!f) V) {H : Sym} (hp : H.Pos)
    (hd : diagnostic V = H.mat) (hm : MicroBox f H)
    (hn : nominal H f ((Diagnostic.contact f) ^ 2) ≤ 1) :
    Fiber.loss H.mat (anchor V) (wSad f) ≤ capTarget f := by
  obtain ⟨T, hT, hR, hcost⟩ := hv
  have hV_sym : V.IsSymm := (closedFacePositive ⟨T, hT, hR, hcost⟩).isHermitian.isSymm
  have hP_pd : (P (!f) - uComp f).PosDef := by
    apply pdThree
    · ext i j; cases f <;> fin_cases i <;> fin_cases j <;> rfl
    all_goals cases f <;> upper_norm
  have hQ_pd : (G⁻¹ - (2 : ℝ) • uComp f).PosDef := by
    rw [precision_eq]
    apply pdThree
    · ext i j; cases f <;> fin_cases i <;> fin_cases j <;> rfl
    all_goals cases f <;> upper_norm
  have hlam : 0 ≤ lamComp := by upper_norm
  have hmu : 0 ≤ muComp := by upper_norm
  unfold faceCost at hcost
  rw [← penalty_eq] at hcost
  have hdual := faceDual (lam := lamComp) (e := 0) hT hR hP_pd.posSemidef hQ_pd hlam le_rfl
    (le_rfl : V.trace ≤ V.trace) hcost
  simp only [zero_mul, add_zero] at hdual
  have hlogQ : -yQComp f ≤ log (G.det * (G⁻¹ - (2 : ℝ) • uComp f).det) := by
    rw [precision_eq]
    apply log_neg_of_exp_series (by cases f <;> upper_norm) (by cases f <;> upper_norm) 12
    cases f <;> upper_norm
  obtain ⟨hW0, hslW0, hlogW0⟩ := tight_W0_data f
  have hds := (directionalSupport hp hW0 f (sq_nonneg _)).trans hn
  have hB := tight_contact_lower f
  have hds_tight : (pairing Diagnostic.precision H - pairing (tightW0 f) H) / 2 ≤
      1 - lowerLogN 8 (covariance.det * (tightW0 f).det) / 2 -
        tightB f * Diagnostic.slope (tightW0 f) f := by
    have hmulB := mul_le_mul_of_nonneg_right hB hslW0
    linarith only [hds, hlogW0, hmulB]
  have hbox := linear_box_upper hm (cCompA f) (cCompB f) (cCompD f)
  have hnum : lamComp * (1 + yQComp f / 2) +
      muComp * (1 - lowerLogN 8 (covariance.det * (tightW0 f).det) / 2 -
        tightB f * Diagnostic.slope (tightW0 f) f) +
      (cCompA f * (h0 f).a + 2 * cCompB f * (h0 f).b + cCompD f * (h0 f).d +
       |cCompA f| * ea + 2 * |cCompB f| * eb + |cCompD f| * ed) ≤ capTarget f := by
    cases f <;> upper_norm
  rw [← uComp_score_eq f hV_sym hd]
  have hmulQ : lamComp * (1 - log (G.det * (G⁻¹ - (2 : ℝ) • uComp f).det) / 2) ≤
      lamComp * (1 + yQComp f / 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hlogQ]) hlam
  have hmulW := mul_le_mul_of_nonneg_left hds_tight hmu
  linarith only [hdual, hmulQ, hmulW, hbox, hnum]

end LeftCert

private theorem mixed_le_capTarget (f : Bool) :
    mixed f (Diagnostic.contact f) ≤ capTarget f := by
  have hne : (Peak.Upper.mixedValues (fun K =>
      Peak.nominalCost K (Diagnostic.coord f) ((Diagnostic.contact f) ^ 2) ≤ 1)).Nonempty := by
    obtain ⟨S, V, q, hfit, hq, _⟩ := Peak.Upper.shell_optimum_closed f
      (right_mem_Icc.mpr (sq_nonneg _))
    exact ⟨_, Peak.Upper.fits_mem (sq_nonneg _) hfit hq⟩
  apply csSup_le hne
  rintro _ ⟨S, V, q, hs, hv, same, hnom, hq, rfl⟩
  have hD_pd : (diagnostic S).PosDef := (closedFacePositive hs).submatrix (Fin.succ_injective 2)
  obtain ⟨H, hp, hH⟩ := matrixCoversAll hD_pd
  have hdS : diagnostic S = H.mat := hH.symm
  have hdV : diagnostic V = H.mat := same.symm.trans hH.symm
  have hn : nominal H f ((Diagnostic.contact f) ^ 2) ≤ 1 := by
    rwa [Diagnostic.nominalAgrees, hH]
  have hc : competing H (!f) ≤ 1 := by
    cases f
    · exact competing_le_one_of_closedFace true hs hp hdS
    · exact competing_le_one_of_closedFace false hv hp hdV
  have hbox := micro_box f hp (tight_contact_lower f) hn hc
  have hS_cap : Fiber.loss H.mat (anchor S) (wSad f) ≤ capTarget f := by
    cases f
    · exact comp_face_upper false hs hp hdS hbox hn
    · exact nom_face_upper true hs hdS hbox
  have hV_cap : Fiber.loss H.mat (anchor V) (wSad f) ≤ capTarget f := by
    cases f
    · exact nom_face_upper false hv hdV hbox
    · exact comp_face_upper true hv hp hdV hbox hn
  have hlow := Fiber.lower hD_pd (q • anchor S + (1 - q) • anchor V) (wSad f)
  rw [Fiber.loss_affine _ _ _ _ (by ring), hdS] at hlow
  have hmix_le : q * Fiber.loss H.mat (anchor S) (wSad f) +
      (1 - q) * Fiber.loss H.mat (anchor V) (wSad f) ≤ capTarget f := by
    have h1 := mul_le_mul_of_nonneg_left hS_cap hq.1
    have h2 := mul_le_mul_of_nonneg_left hV_cap (sub_nonneg.mpr hq.2)
    linarith only [h1, h2]
  rw [hdS]
  exact hlow.trans hmix_le

/-- **Strict upper bounds (five-decimal rounding).** The left limits at contact
of the worked-design minimax curves are strictly below `1.951555` (label 1,
`f = true`) and `2.021825` (label 2, `f = false`). -/
theorem worked_left_limit_upper_rounding :
    mixed true (Diagnostic.contact true) < (1.951555 : ℝ) ∧
    mixed false (Diagnostic.contact false) < (2.021825 : ℝ) :=
  ⟨(mixed_le_capTarget true).trans_lt (by norm_num [capTarget]),
   (mixed_le_capTarget false).trans_lt (by norm_num [capTarget])⟩

/-- **Strict upper bounds.** The left limits at contact of
the worked-design minimax curves are strictly below `1.95156` (label 1,
`f = true`) and `2.02183` (label 2, `f = false`). -/
theorem worked_left_limit_upper :
    mixed true (Diagnostic.contact true) < (1.95156 : ℝ) ∧
    mixed false (Diagnostic.contact false) < (2.02183 : ℝ) :=
  ⟨worked_left_limit_upper_rounding.1.trans (by norm_num),
   worked_left_limit_upper_rounding.2.trans (by norm_num)⟩

/-- **Five-decimal rounding enclosures.** Both worked-design left-limit heights
lie strictly inside `(1.951545, 1.951555)` (label 1, rounds to `1.95155`) and
`(2.021815, 2.021825)` (label 2, rounds to `2.02182`). -/
theorem worked_left_limit_rounding :
    mixed true (Diagnostic.contact true) ∈ Ioo (1.951545 : ℝ) 1.951555 ∧
    mixed false (Diagnostic.contact false) ∈ Ioo (2.021815 : ℝ) 2.021825 :=
  ⟨⟨worked_left_limit_lower_rounding.1, worked_left_limit_upper_rounding.1⟩,
   ⟨worked_left_limit_lower_rounding.2, worked_left_limit_upper_rounding.2⟩⟩

/-- Same five-decimal rounding enclosures stated directly for the `labelValue`
left-limit expression of `Contact.closed_left_limit`. -/
theorem worked_left_limit_labelValue_rounding :
    labelValue FactorIndex noise
        (twoFaces (Diagnostic.coord true) (Diagnostic.coord false))
        (freeFace (Diagnostic.coord true)) 1
        (spike ((Diagnostic.contact true) ^ 2) (registry (Diagnostic.coord true))) ∈
      Ioo (1.951545 : ℝ) 1.951555 ∧
    labelValue FactorIndex noise
        (twoFaces (Diagnostic.coord false) (Diagnostic.coord true))
        (freeFace (Diagnostic.coord false)) 1
        (spike ((Diagnostic.contact false) ^ 2) (registry (Diagnostic.coord false))) ∈
      Ioo (2.021815 : ℝ) 2.021825 := by
  have h1 := (worked_left_limit_eq true).1
  have h2 := (worked_left_limit_eq false).1
  simp only [Bool.not_true, Bool.not_false] at h1 h2
  rw [h1, h2]
  exact worked_left_limit_rounding

/-- Explicit five-decimal rounding error corollary: both left-limit heights lie
strictly within `5 × 10⁻⁶` of `1.95155` (label 1) and `2.02182` (label 2). -/
theorem worked_left_limit_rounding_abs :
    |mixed true (Diagnostic.contact true) - 1.95155| < 5 / 10 ^ 6 ∧
    |mixed false (Diagnostic.contact false) - 2.02182| < 5 / 10 ^ 6 := by
  obtain ⟨⟨hl1, hu1⟩, ⟨hl2, hu2⟩⟩ := worked_left_limit_rounding
  exact ⟨abs_sub_lt_iff.mpr ⟨by linarith only [hu1], by linarith only [hl1]⟩,
    abs_sub_lt_iff.mpr ⟨by linarith only [hu2], by linarith only [hl2]⟩⟩

/-- **Two-sided enclosures.** Both worked-design left-limit heights
lie strictly inside `(1.95154, 1.95156)` (label 1) and `(2.02181, 2.02183)`
(label 2). -/
theorem worked_left_limit_enclosure :
    mixed true (Diagnostic.contact true) ∈ Ioo (1.95154 : ℝ) 1.95156 ∧
    mixed false (Diagnostic.contact false) ∈ Ioo (2.02181 : ℝ) 2.02183 :=
  ⟨⟨worked_left_limit_lower.1, worked_left_limit_upper.1⟩,
   ⟨worked_left_limit_lower.2, worked_left_limit_upper.2⟩⟩

/-- Same two-sided enclosures stated directly for the `labelValue` left-limit
expression of `Contact.closed_left_limit`. -/
theorem worked_left_limit_labelValue_enclosure :
    labelValue FactorIndex noise
        (twoFaces (Diagnostic.coord true) (Diagnostic.coord false))
        (freeFace (Diagnostic.coord true)) 1
        (spike ((Diagnostic.contact true) ^ 2) (registry (Diagnostic.coord true))) ∈
      Ioo (1.95154 : ℝ) 1.95156 ∧
    labelValue FactorIndex noise
        (twoFaces (Diagnostic.coord false) (Diagnostic.coord true))
        (freeFace (Diagnostic.coord false)) 1
        (spike ((Diagnostic.contact false) ^ 2) (registry (Diagnostic.coord false))) ∈
      Ioo (2.02181 : ℝ) 2.02183 := by
  have h1 := (worked_left_limit_eq true).1
  have h2 := (worked_left_limit_eq false).1
  simp only [Bool.not_true, Bool.not_false] at h1 h2
  rw [h1, h2]
  exact worked_left_limit_enclosure

end
end ConfidenceBalls.Worked
