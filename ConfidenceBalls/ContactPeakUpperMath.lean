module

public import ConfidenceBalls.ContactPeak
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

/-! The matrix log-determinant inequality used by each dual witness. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real
open scoped Matrix MatrixOrder

private theorem factor {T : M3} (h : T.PosSemidef) : ∃ K : M3, Kᴴ*K=T := by
  let K := CFC.sqrt T
  have hk : K.PosSemidef := (CFC.sqrt_nonneg T).posSemidef
  exact ⟨K,by rw [hk.isHermitian.eq]; exact CFC.sqrt_mul_sqrt_self T h.nonneg⟩

theorem traceProductNonnegative {M T : M3} (hM : M.PosSemidef) (hT : T.PosSemidef) :
    0 ≤ (M*T).trace := by
  obtain ⟨K,rfl⟩ := factor hT
  have h := (hM.mul_mul_conjTranspose_same K).trace_nonneg
  rw [Matrix.trace_mul_cycle] at h
  rwa [Matrix.trace_mul_comm (Kᴴ*K) M] at h

theorem logDetTrace {N : M3} (h : N.PosDef) : log N.det ≤ N.trace-3 := by
  have p := h.eigenvalues_pos
  rw [h.isHermitian.trace_eq_sum_eigenvalues,h.isHermitian.det_eq_prod_eigenvalues,
    Fin.prod_univ_three,Fin.sum_univ_three]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [log_mul (mul_ne_zero (p 0).ne' (p 1).ne') (p 2).ne',log_mul (p 0).ne' (p 1).ne']
  linarith [log_le_sub_one_of_pos (p 0), log_le_sub_one_of_pos (p 1),log_le_sub_one_of_pos (p 2)]

/-- The noncommuting form of the Gaussian log-determinant inequality. -/
theorem logDetTraceProduct {M T : M3} (hM : M.PosDef) (hT : T.PosDef) :
    log (M.det*T.det) ≤ (M*T).trace-3 := by
  obtain ⟨K,fac⟩ := factor hT.posSemidef
  have hK : IsUnit K := by
    apply (Matrix.isUnit_iff_isUnit_det K).mpr
    apply isUnit_iff_ne_zero.mpr
    intro hn
    have hh := congrArg Matrix.det fac
    rw [Matrix.det_mul, hn, mul_zero] at hh
    exact hT.det_pos.ne' hh.symm
  have hn := hM.mul_mul_conjTranspose_same (B := K) (Matrix.vecMul_injective_of_isUnit hK)
  have he := logDetTrace hn
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm (Kᴴ*K) M] at he
  rw [← fac,Matrix.det_mul]
  convert he using 2
  · rw [Matrix.det_mul,Matrix.det_mul]; ring

/-- A face's variational Gaussian penalty gives a dual bound on a linear loss. -/
theorem faceDual {S T P U : M3} {lam e bound : ℝ} (hT : T.PosDef) (hR : (S-T).PosSemidef)
    (hP : (P-U).PosSemidef) (hU : (G⁻¹-(2:ℝ) • U).PosDef) (hl : 0 ≤ lam) (he : 0 ≤ e)
    (htr : S.trace ≤ bound)
    (cost : ((G⁻¹*T).trace-3-log (T.det/G.det))/2+(P*(S-T)).trace ≤ 1) :
    lam*(U*S).trace+e*S.trace ≤ lam*(1-log (G.det*(G⁻¹-(2:ℝ) • U).det)/2)+e*bound := by
  let Q : M3 := G⁻¹-(2:ℝ) • U
  have hq : Q.PosDef := hU
  have hgd := designPositive.2.det_pos
  have hqt := logDetTraceProduct hq hT
  rw [log_mul hq.det_pos.ne' hT.det_pos.ne'] at hqt
  change _ ≤ ( (G⁻¹-(2:ℝ) • U)*T).trace-3 at hqt
  rw [sub_mul,Matrix.smul_mul, Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul] at hqt
  have hr := traceProductNonnegative hP hR
  rw [sub_mul,Matrix.trace_sub, mul_sub U, Matrix.trace_sub] at hr
  rw [log_div hT.det_pos.ne' hgd.ne'] at cost
  change _ ≤ lam*(1-log (G.det*Q.det)/2)+e*bound
  rw [log_mul hgd.ne' hq.det_pos.ne']
  have hu : (U*S).trace ≤ 1-(log G.det+log Q.det)/2 := by linarith
  exact add_le_add (mul_le_mul_of_nonneg_left hu hl) (mul_le_mul_of_nonneg_left htr he)

end ConfidenceBalls.Contact.Peak.Upper
