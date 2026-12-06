module

public import ConfidenceBalls.MultiWishartLocal

/-! Compact tilting tests for all positive semidefinite Grams. The
density rate at a singular Gram is treated by positive regularization,
and a separate tilt controls arbitrarily large matrix entries. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory Filter TraceGaussian
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

theorem continuous_score (G T : Matrix ι ι ℝ) : Continuous (score G T) := by
  unfold score;fun_prop

theorem score_self {G H : Matrix ι ι ℝ} (hH : H.PosDef) : score G H H=divergence G H := by
  rw [score,divergence,Matrix.sub_mul,Matrix.trace_sub,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),Matrix.trace_one];ring

/-- This closed set includes every singular positive semidefinite Gram. -/
def bad (G : Matrix ι ι ℝ) (q : ℝ) : Set (Matrix ι ι ℝ) :=
  {H | H.PosSemidef ∧ H.det ≤ exp ((G⁻¹*H).trace-(Fintype.card ι : ℝ)+log G.det-2*q)}

theorem closed_bad (G : Matrix ι ι ℝ) (q : ℝ) : IsClosed (bad G q) := by
  change IsClosed ({H : Matrix ι ι ℝ | H.PosSemidef} ∩ {H | H.det≤exp ((G⁻¹*H).trace-(Fintype.card ι : ℝ)+log G.det-2*q)})
  exact (show IsClosed {H : Matrix ι ι ℝ | H.PosSemidef} from isClosed_setOfPred_posSemidef).inter
    (isClosed_le (by fun_prop) (by fun_prop))

theorem mem_bad {G H : Matrix ι ι ℝ} (hH : H.PosSemidef) {q : ℝ} :
    H∈bad G q ↔ ¬H.PosDef ∨ q≤divergence G H := by
  change (_ ∧ _) ↔ _
  rw [and_iff_right hH]
  by_cases hh : H.PosDef
  · simp only [hh,not_true_eq_false,false_or]
    rw [← log_le_iff_le_exp hh.det_pos,divergence]
    constructor <;> intro he <;> linarith
  · simp only [hh,not_false_eq_true,true_or,iff_true]
    rw [not_ne_iff.mp (fun h => hh (hH.posDef_iff_det_ne_zero.mpr h))]
    exact exp_nonneg _

theorem singular_tilt {G H : Matrix ι ι ℝ} (hH : H.PosSemidef) (hn : H.det=0) (q : ℝ) :
    ∃ T : Matrix ι ι ℝ, T.PosDef ∧ q < score G T H := by
  let k : ℝ := Fintype.card ι
  let a := log G.det-k+(G⁻¹*H).trace-2*q
  have hc : Continuous (fun t : ℝ => (H+t • (1:Matrix ι ι ℝ)).det) := by fun_prop
  have ht : Tendsto (fun t : ℝ => (H+t • (1:Matrix ι ι ℝ)).det) (𝓝[>]0) (𝓝 0) := by
    simpa [hn] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hposE : ∀ᶠ t : ℝ in 𝓝[>]0, 0<t := self_mem_nhdsWithin
  obtain ⟨t, hpos,hlt⟩ := (hposE.and (ht.eventually (gt_mem_nhds (exp_pos a)))).exists
  change 0<t at hpos
  let T := H+t • (1:Matrix ι ι ℝ)
  have hT : T.PosDef := PosDef.posSemidef_add hH ((PosDef.one : (1:Matrix ι ι ℝ).PosDef).smul hpos)
  have hlog : log T.det < a := (log_lt_iff_lt_exp hT.det_pos).mpr hlt
  have hid : T⁻¹*H = 1-t • T⁻¹ := by
    have hh : T⁻¹*T=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT.det_pos.ne')
    change T⁻¹*(H+t • 1)=1 at hh
    rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one] at hh
    exact eq_sub_of_add_eq hh
  have htr : (T⁻¹*H).trace≤k := by
    rw [hid,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one]
    exact sub_le_self _ (mul_nonneg hpos.le hT.inv.posSemidef.trace_nonneg)
  refine ⟨T,hT,?_⟩
  rw [score,Matrix.sub_mul,Matrix.trace_sub]
  dsimp only [a] at hlog
  linarith

theorem witness {G H : Matrix ι ι ℝ} {a b : ℝ} (h : H∈bad G b) (hab : a<b) :
    ∃ T : Matrix ι ι ℝ, T.PosDef ∧ a<score G T H := by
  by_cases hp : H.PosDef
  · exact ⟨H,hp,(score_self hp).symm ▸ hab.trans_le (((mem_bad h.1).mp h).resolve_left (not_not.mpr hp))⟩
  · exact singular_tilt h.1 (not_ne_iff.mp (fun he=>hp (h.1.posDef_iff_det_ne_zero.mpr he))) a

private theorem precision_decrease {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    ∃ t : ℝ, 0<t ∧ (G⁻¹-t • (1:Matrix ι ι ℝ)).PosDef := by
  let U : Matrix ι ι ℝ := hG.inv.isHermitian.eigenvectorUnitary
  let v := hG.inv.isHermitian.eigenvalues
  let t := (1+∑i,(v i)⁻¹)⁻¹
  have hv (i : ι) : 0<v i := hG.inv.eigenvalues_pos i
  have hs : 0≤∑i,(v i)⁻¹ := Finset.sum_nonneg fun i _=>inv_nonneg.mpr (hv i).le
  have ht : 0<t := inv_pos.mpr (by linarith)
  have hw (i : ι) : t<v i := by
    apply (inv_lt_comm₀ (by linarith : 0<1+∑i,(v i)⁻¹) (hv i)).mpr
    have he := Finset.single_le_sum (f := fun i=>(v i)⁻¹) (fun j _=>inv_nonneg.mpr (hv j).le) (Finset.mem_univ i)
    linarith
  have hi : Function.Injective (Uᵀ.mulVec) := by
    intro x y he
    have he' := congrArg U.mulVec he
    simpa only [mulVec_mulVec,show U*Uᵀ=1 from unitary_right hG.inv.posSemidef,one_mulVec] using he'
  have hmat : (G⁻¹-t • (1:Matrix ι ι ℝ))=U*diagonal (fun i=>v i-t)*Uᵀ := by
    have hd : diagonal (fun i=>v i-t)=diagonal v-t • (1 : Matrix ι ι ℝ) := by
      have hc : diagonal (fun _ : ι=>t)=t • (1:Matrix ι ι ℝ) := by
        ext i j;by_cases he : i=j <;> simp [he]
      rw [← hc,← diagonal_sub]
    rw [hd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      show U*Uᵀ=1 from unitary_right hG.inv.posSemidef,show G⁻¹=U*diagonal v*Uᵀ from spectral_factor hG.inv.posSemidef]
  have hdiag : (diagonal (fun i=>v i-t)).PosDef := .diagonal (fun i=>sub_pos.mpr (hw i))
  refine ⟨t,ht,?_⟩
  rw [hmat]
  simpa only [conjTranspose_eq_transpose_of_trivial,transpose_transpose] using hdiag.conjTranspose_mul_mul_same hi

/-- One tilt has a positive multiple of the ordinary trace as its
score, and covers the unbounded part of the attainable Gram cone. -/
theorem trace_witness {G : Matrix ι ι ℝ} (hG : G.PosDef) (q : ℝ) :
    ∃ T : Matrix ι ι ℝ, T.PosDef ∧ ∃ R : ℝ, ∀ H : Matrix ι ι ℝ,
      R<H.trace → q<score G T H := by
  obtain ⟨t,ht,hp⟩:=precision_decrease hG
  let T := (G⁻¹-t • (1:Matrix ι ι ℝ))⁻¹
  have he : T⁻¹-G⁻¹= -t • (1:Matrix ι ι ℝ) := by
    let _ := hp.isUnit.invertible
    dsimp [T];rw [Matrix.inv_inv_of_invertible];module
  refine ⟨T,hp.inv,(2*q-log G.det+log T.det)/t,?_⟩
  intro H hh
  rw [score,he,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul]
  linarith [(div_lt_iff₀ ht).mp hh]

omit [Fintype ι] [DecidableEq ι] in
theorem empirical_psd (X : ρ→ι→ℝ) : (empirical X).PosSemidef := by
  apply PosSemidef.smul _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Matrix.posSemidef_sum
  intro r _
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (X r)

omit [DecidableEq ι] in
theorem entry_le_trace (X : ρ → ι → ℝ) (i j : ι) : |empirical X i j|≤(empirical X).trace := by
  let Z := scatter X
  have hdiag (k : ι) : 0≤Z k k := by rw [show Z=scatter X from rfl,scatter_entry]; exact Finset.sum_nonneg fun r _=>mul_self_nonneg _
  have hsum (k : ι) : Z k k≤Z.trace := Finset.single_le_sum (fun j _=>hdiag j) (Finset.mem_univ k)
  have hb : |Z i j|≤(Z i i+Z j j)/2 := by
    dsimp only [Z]
    rw [scatter_entry,scatter_entry,scatter_entry,← Finset.sum_add_distrib,Finset.sum_div]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro r _
    rw [abs_mul]
    nlinarith [sq_nonneg (|X r i|-|X r j|),sq_abs (X r i),sq_abs (X r j)]
  have he : |Z i j|≤Z.trace := by linarith [hsum i,hsum j]
  change |(Fintype.card ρ : ℝ)⁻¹*Z i j| ≤ ((Fintype.card ρ : ℝ)⁻¹ • Z).trace
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),Matrix.trace_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Nat.cast_nonneg _))

end
end ConfidenceBalls.MultiGaussian
