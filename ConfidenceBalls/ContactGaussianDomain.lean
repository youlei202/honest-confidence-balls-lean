module

public import ConfidenceBalls.ContactGaussianConjugate

/-! A support normal with a finite conjugate belongs to the interior of the
Gaussian moment domain. The proof tests arbitrary rank-one covariance
inflations, including the zero-precision boundary of the domain. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

theorem finite_domain {G A : Matrix ι ι ℝ} (hG : G.PosDef) (hA : A.IsSymm)
    (s K : ℝ) (h : ∀ R : Matrix ι ι ℝ, R.PosDef → s*(A*R).trace-divergence G R≤K) :
    (G⁻¹-(2*s) • A).PosDef := by
  let P:=G⁻¹-(2*s) • A
  have hp : P.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (hG.inv.isHermitian.isSymm.sub (hA.smul _))
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hp
  intro x hx
  simp only [star_trivial]
  change 0<Gram.loss P x
  by_contra! hz
  have hxx : 0<x ⬝ᵥ x := by simpa [Gram.loss] using Gram.loss_pos (S := (1:Matrix ι ι ℝ)) Matrix.PosDef.one hx
  let k:=2*K+P.trace-(Fintype.card ι:ℝ)+log G.det
  let u:=exp k/(x ⬝ᵥ x)
  let R : Matrix ι ι ℝ:=1+spike u x
  have hu : 0<u := div_pos (exp_pos _) hxx
  have hR : R.PosDef := by
    have hh : (vecMulVec x x).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x
    exact Matrix.PosDef.one.add_posSemidef (hh.smul hu.le)
  have he : R.det=1+u*(x ⬝ᵥ x) := by
    change (1+u • vecMulVec x x).det=_
    rw [← smul_vecMulVec,vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,smul_eq_mul]
  have hdet : k<log R.det := by
    rw [he,div_mul_cancel₀ (exp k) hxx.ne']
    calc
      k = log (exp k) := (log_exp _).symm
      _ < _ := log_lt_log (exp_pos _) (by linarith)
  have htr : (P*R).trace≤P.trace := by
    change (P*(1+u • vecMulVec x x)).trace≤_
    rw [Matrix.mul_add,trace_add,mul_one,Matrix.mul_smul,trace_smul,smul_eq_mul,
      mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hu.le hz)
  have hP : (P*R).trace=(G⁻¹*R).trace-2*s*(A*R).trace := by
    rw [show P=G⁻¹-(2*s) • A from rfl,Matrix.sub_mul,trace_sub,Matrix.smul_mul,trace_smul,smul_eq_mul]
  have hh:=h R hR
  unfold divergence at hh
  dsimp only [k] at hdet
  linarith

theorem central_trial (a : η) {τ : ℝ} (hτ : 0<τ) {G R : Matrix ι ι ℝ}
    (hG : G.PosDef) (hR : R.PosDef) (e : ι→ℝ) :
    rankRate η τ G e 0 (τ • R)≤τ*divergence G R ∧
    freeRate η τ G e (τ • R)≤τ*divergence G R := by
  simpa only [tiltedDiagnostic,spike,zero_smul,zero_add,zero_mul,zero_div,add_zero] using
    tiltedDiagnostic_cost a hτ (b := 0) le_rfl hG hR e (0 : ι→ℝ)

section Support

variable {G A : Matrix ι ι ℝ} {e f : ι→ℝ} {τ : ℝ}
    (c : SupportingContact {H : Matrix ι ι ℝ | H.PosDef}
      (fun p=>rankRate η τ G e p.2 p.1) (freeRate η τ G f))

/-- Both moment-domain conditions follow from the same deterministic supports
as the contact error comparison. -/
theorem contact_domain (a : η) (hτ : 0<τ) (hG : G.PosDef) (hA : A.IsSymm)
    (hsc : ∀ H : Matrix ι ι ℝ, H.PosDef→c.score H=(A*H).trace) :
    A≠0 ∧ (G⁻¹-(2*(1:ℝ)) • A).PosDef ∧ (G⁻¹-(2*(-c.ratio)) • A).PosDef := by
  let h:=c.score c.point
  have ns (R : Matrix ι ι ℝ) (hr : R.PosDef) : (A*R).trace-divergence G R≤(h+c.slope*c.bias-1)/τ := by
    have hn:= (c.nominal_support (τ • R) (hr.smul hτ) 0 le_rfl).trans (central_trial a hτ hG hr e).1
    rw [hsc _ (hr.smul hτ),Matrix.mul_smul,trace_smul,smul_eq_mul] at hn
    rw [le_div_iff₀ hτ];dsimp only [h];linarith
  have cs (R : Matrix ι ι ℝ) (hr : R.PosDef) : (-c.ratio)*(A*R).trace-divergence G R≤(-c.ratio*h-1)/τ := by
    have hn:= (c.competing_support (τ • R) (hr.smul hτ)).trans (central_trial a hτ hG hr f).2
    rw [hsc _ (hr.smul hτ),Matrix.mul_smul,trace_smul,smul_eq_mul] at hn
    rw [le_div_iff₀ hτ];dsimp only [h];linarith
  have hne : A≠0 := by
    intro hz
    have hn:= (c.competing_support (τ • G) (hG.smul hτ)).trans (central_trial a hτ hG hG f).2
    rw [hsc _ (hG.smul hτ),hsc _ c.point_mem,hz,zero_mul,zero_mul,trace_zero,divergence_self hG] at hn
    linarith
  exact ⟨hne,finite_domain hG hA 1 _ (fun R hr=>by simpa only [one_mul] using ns R hr),
    finite_domain hG hA _ _ cs⟩

end Support
end
end ConfidenceBalls.Contact
