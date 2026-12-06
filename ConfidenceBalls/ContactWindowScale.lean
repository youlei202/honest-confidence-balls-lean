module

public import ConfidenceBalls.ContactGaussianTheorem
public import ConfidenceBalls.ContactGaussianPoint

/-! Positive homogeneity of both Gaussian testing rates in the dimension
ratio, diagnostic Gram and squared bias. This describes the two-face
testing exponent at every positive error budget by the already computed
unit-budget contact. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

omit [Fintype ι] [DecidableEq ι] in
private theorem tilt_rescale (v b s : ℝ) (T : Matrix ι ι ℝ) (q : ι→ℝ) :
    tiltedDiagnostic (s*v) (s*b) T q=s•tiltedDiagnostic v b T q := by
  simp only [tiltedDiagnostic,spike,smul_add,smul_smul]

private theorem rank_scale_le (a : η) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {v b s : ℝ} (hv : 0<v) (hb : 0≤b) (hs : 0<s) (e : ι→ℝ) :
    rankRate η (s*v) G e (s*b) (s•H)≤s*rankRate η v G e b H := by
  obtain ⟨T,q,hT,hObs,he⟩:=rank_realized a hG hH hv hb e
  have hh:=(tiltedDiagnostic_cost a (mul_pos hs hv) (mul_nonneg hs.le hb) hG hT e q).1
  rw [←he,hObs,← tilt_rescale]
  exact hh.trans_eq (by ring)

theorem rank_scale (a : η) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {v b s : ℝ} (hv : 0<v) (hb : 0≤b) (hs : 0<s) (e : ι→ℝ) :
    rankRate η (s*v) G e (s*b) (s•H)=s*rankRate η v G e b H := by
  apply le_antisymm (rank_scale_le a hG hH hv hb hs e)
  have hh:=rank_scale_le a hG (hH.smul hs) (mul_pos hs hv) (mul_nonneg hs.le hb) (inv_pos.mpr hs) e
  simp only [inv_mul_cancel_left₀ hs.ne',smul_smul,inv_mul_cancel₀ hs.ne',one_smul] at hh
  simpa only [mul_inv_cancel_left₀ hs.ne'] using mul_le_mul_of_nonneg_left hh hs.le

private theorem free_scale_le (a : η) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {v s : ℝ} (hv : 0<v) (hs : 0<s) {e : ι→ℝ} (he : e≠0) :
    freeRate η (s*v) G e (s•H)≤s*freeRate η v G e H := by
  let b:=freeLength v G H e
  have hb : 0≤b:=le_max_left ..
  obtain ⟨T,q,hT,hObs,eqn⟩:=rank_realized a hG hH hv hb e
  have hh:=(tiltedDiagnostic_cost a (mul_pos hs hv) (mul_nonneg hs.le hb) hG hT e q).2
  rw [(free_affine_support a hv hG hH he).1,←eqn,hObs,← tilt_rescale]
  exact hh.trans_eq (by ring)

theorem free_scale (a : η) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {v s : ℝ} (hv : 0<v) (hs : 0<s) {e : ι→ℝ} (he : e≠0) :
    freeRate η (s*v) G e (s•H)=s*freeRate η v G e H := by
  apply le_antisymm (free_scale_le a hG hH hv hs he)
  have hh:=free_scale_le a hG (hH.smul hs) (mul_pos hs hv) (inv_pos.mpr hs) he
  simp only [inv_mul_cancel_left₀ hs.ne',smul_smul,inv_mul_cancel₀ hs.ne',one_smul] at hh
  simpa only [mul_inv_cancel_left₀ hs.ne'] using mul_le_mul_of_nonneg_left hh hs.le

def testingCosts (v : ℝ) (G : DiagnosticMatrix) (i j : Fin 2) (B : ℝ) : Set ℝ :=
  {z | ∃H : DiagnosticMatrix,H.PosDef ∧ z=max (rankRate (Fin 2) v G (registry i) B H) (freeRate (Fin 2) v G (registry j) H)}

def testingExponent (v : ℝ) (G : DiagnosticMatrix) (i j : Fin 2) (B : ℝ):=sInf (testingCosts v G i j B)

private theorem costs_nonempty (v : ℝ) (G : DiagnosticMatrix) (i j : Fin 2) (B : ℝ) : (testingCosts v G i j B).Nonempty :=
  ⟨_,1,Matrix.PosDef.one,rfl⟩

private theorem costs_nonnegative {v B : ℝ} (hv : 0<v) (hb : 0≤B) {G : DiagnosticMatrix} (hG : G.PosDef) (i j : Fin 2) :
    0∈lowerBounds (testingCosts v G i j B) := by
  rintro z ⟨H,hH,rfl⟩
  apply le_trans _ (le_max_left ..)
  obtain ⟨T,q,hT,_,he⟩:=rank_realized (0:Fin 2) hG hH hv hb (registry i)
  rw [←he]
  exact add_nonneg (mul_nonneg hv.le (divergence_nonneg hG hT))
    (div_nonneg (mul_nonneg hb (Gram.loss_nonneg hG.inv.posSemidef _)) (by norm_num))

theorem testing_lt_budget {v b s : ℝ} (hv : 0<v) (hb : 0≤b) (hs : 0<s)
    {G : DiagnosticMatrix} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j) :
    testingExponent (s*v) G i j (s*b)<s ↔ b<squaredContact v G i j := by
  let e:=registry i
  let f:=registry j
  have hne : f≠0:=by intro he;have hh:=congrFun he j;simp [f,registry] at hh
  have hg:=(paper_contact_geometry hG hv i j hij).2.2.2 b hb
  rw [testingExponent,csInf_lt_iff (by exact ⟨0,costs_nonnegative (mul_pos hs hv) (mul_nonneg hs.le hb) hG i j⟩)
    (costs_nonempty ..),←hg.1]
  constructor
  · rintro ⟨u,⟨H,hH,rfl⟩,hh⟩
    let T:=s⁻¹•H
    have hT : T.PosDef:=hH.smul (inv_pos.mpr hs)
    have he : s•T=H:=by simp [T,smul_smul,hs.ne']
    rw [←he,rank_scale (0:Fin 2) hG hT hv hb hs e,free_scale (0:Fin 2) hG hT hv hs hne] at hh
    refine ⟨T,hT,?_,?_⟩
    · exact (mul_lt_mul_iff_right₀ hs).mp (by simpa only [mul_one] using (le_max_left ..).trans_lt hh)
    · exact (mul_lt_mul_iff_right₀ hs).mp (by simpa only [mul_one] using (le_max_right ..).trans_lt hh)
  · rintro ⟨H,hH,hN,hJ⟩
    refine ⟨_,⟨s•H,hH.smul hs,rfl⟩,?_⟩
    rw [rank_scale (0:Fin 2) hG hH hv hb hs,free_scale (0:Fin 2) hG hH hv hs hne]
    exact max_lt ((mul_lt_mul_of_pos_left hN hs).trans_eq (mul_one s)) ((mul_lt_mul_of_pos_left hJ hs).trans_eq (mul_one s))

theorem testing_le_at_contact {v s : ℝ} (hv : 0<v) (hs : 0<s)
    {G : DiagnosticMatrix} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j) :
    testingExponent (s*v) G i j (s*squaredContact v G i j)=s := by
  let b:=squaredContact v G i j
  have geom:=paper_contact_geometry hG hv i j hij
  have hn : registry j≠0:=by intro h;have hh:=congrFun h j;simp [registry] at hh
  obtain ⟨H,hH,hN,hJ⟩:=(geom.2.2.2 b geom.1.le).2.mpr le_rfl
  apply le_antisymm _ (le_of_not_gt (fun h=>(lt_irrefl b) ((testing_lt_budget hv geom.1.le hs hG i j hij).mp h)))
  apply (csInf_le ⟨0,costs_nonnegative (mul_pos hs hv) (mul_nonneg hs.le geom.1.le) hG i j⟩
    (show max (rankRate (Fin 2) _ G (registry i) (s*b) (s•H)) (freeRate (Fin 2) _ G (registry j) (s•H))∈testingCosts (s*v) G i j (s*b) from ⟨s•H,hH.smul hs,rfl⟩)).trans
  rw [rank_scale (0:Fin 2) hG hH hv geom.1.le hs,free_scale (0:Fin 2) hG hH hv hs hn]
  exact max_le ((mul_le_mul_of_nonneg_left hN hs.le).trans_eq (mul_one s)) ((mul_le_mul_of_nonneg_left hJ hs.le).trans_eq (mul_one s))

end
end ConfidenceBalls.Contact
