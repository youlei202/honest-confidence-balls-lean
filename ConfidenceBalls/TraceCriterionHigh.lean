module

public import ConfidenceBalls.TraceExperiment
public import ConfidenceBalls.TraceQuantileAddition

/-! A uniformly large effective dimension gives a fixed gain using the
screened diagnostic rule in the actual experiment. The bound depends
only on the removable trace fraction. -/

@[expose] public section

namespace ConfidenceBalls.TraceCriterion

open MeasureTheory ProbabilityTheory Matrix Real Set TraceGaussian TraceExperiment TraceQuantile TraceEnvelope
open scoped ENNReal RealInnerProductSpace Matrix Topology

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem norm_le_sum {C S : Matrix ι ι ℝ} (hC : C.PosSemidef) (hS : S.PosSemidef) :
    ‖mat C‖≤‖mat (C+S)‖ := by
  apply opNorm_le_of_eigenvalues hC (norm_nonneg _)
  intro i
  let z := hC.isHermitian.eigenvectorBasis i
  have he : mat C z=hC.isHermitian.eigenvalues i • z :=
    congrArg (WithLp.toLp 2) (hC.isHermitian.mulVec_eigenvectorBasis i)
  have hz : ‖z‖=1 := hC.isHermitian.eigenvectorBasis.norm_eq_one i
  have hpos : 0 ≤ ⟪z,mat S z⟫ := by
    rw [inner_mat_comm]
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg (z : ι → ℝ)
  have hN := (mat (C+S)).le_opNorm z
  have hinner := real_inner_le_norm z (mat (C+S) z)
  have hadd : mat (C+S) z=mat C z+mat S z := by simp [mat_apply,add_mulVec]
  rw [hadd,inner_add_right,he,real_inner_smul_right,real_inner_self_eq_norm_sq,hz] at hinner
  rw [hz,hadd,he] at hN
  linarith

theorem finite_envelope {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ)
    {L : ℝ} (hL : 0<L) :
    let T := C+K*Kᵀ
    let x := L+log 2
    width C K L ≤ ENNReal.ofReal √(C.trace+28*(√(T.trace*‖mat T‖*x)+‖mat T‖*x)) := by
  let S := K*Kᵀ
  let T := C+S
  have hs : S.PosSemidef := by simpa [S] using Matrix.posSemidef_self_mul_conjTranspose K
  have ht := hC.add hs
  have hCn : ‖mat C‖≤‖mat T‖ := norm_le_sum hC hs
  have hSn : ‖mat S‖≤‖mat T‖ := by simpa [T,add_comm] using norm_le_sum hs hC
  have hCt : C.trace≤T.trace := by dsimp [T];rw [Matrix.trace_add];exact le_add_of_nonneg_right hs.trace_nonneg
  have hSt : S.trace≤T.trace := by dsimp [T];rw [Matrix.trace_add];exact le_add_of_nonneg_left hC.trace_nonneg
  have hh := numerical_envelope (spectrum C hC) (spectrum S hs) ht.trace_nonneg (norm_nonneg (mat T))
    (show 0≤L+log 2 by linarith [log_nonneg (by norm_num : (1:ℝ)≤2)])
    ((trace_square_bound hC).trans (mul_le_mul hCn hCt hC.trace_nonneg (norm_nonneg _)))
    ((trace_square_bound hs).trans (mul_le_mul hSn hSt hs.trace_nonneg (norm_nonneg _))) hCn hSn
  exact (radius_upper hC K hL).trans (ENNReal.ofReal_le_ofReal (sqrt_le_sqrt hh))

/-- If the benchmark is dominated by its trace, a fraction of removed
trace yields a uniform fractional reduction of the minimax radius. -/
theorem high_uniform {α : ℝ} (hα : 0<α) (hα' : α≤1) :
    ∃ D>0, ∃ M>0, ∃ c ∈ Ioo (0:ℝ) 1,
      ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
        {C : Matrix ι ι ℝ} (_hC : C.PosSemidef) (K : Matrix ι κ ℝ)
        {T : Matrix ι ι ℝ} (_hT : T.PosSemidef) (_hT' : T=C+K*Kᵀ) (_hn : T≠0) {L : ℝ},
        M≤L → D*(L*‖mat T‖)≤T.trace → α*T.trace≤(K*Kᵀ).trace →
        (width C K L).toReal ≤ c*normQuantile 0 T L := by
  let w := α/256
  let D := 2/w^2
  let a := 1-α/2
  let b := 1-α/4
  let c := √(a/b)
  have hw : 0<w := by dsimp [w];positivity
  have hw' : w≤1 := by dsimp [w];linarith
  have ha : 0<a := by dsimp [a];linarith
  have hb : 0<b := by dsimp [b];linarith
  have hab : a<b := by dsimp [a,b];linarith
  have hc : 0<c := sqrt_pos.mpr (div_pos ha hb)
  have hc' : c<1 := by apply (sqrt_lt' zero_lt_one).mpr; rw [one_pow];exact (div_lt_one hb).mpr hab
  obtain ⟨M,hM,H⟩ := uniform_matrix_sandwich (ε := α/4) (by positivity) (by linarith)
  refine ⟨D,by dsimp [D];positivity,max M (log 2),hM.trans_le (le_max_left ..),c,⟨hc,hc'⟩,?_⟩
  intro i j _ _ _ _ C hC K T hT hT' hn L hL hlarge hgain
  let V := T.trace
  let σ := ‖mat T‖
  let x := L+log 2
  have hLm := (le_max_left ..).trans hL
  have hL0 := hM.trans_le hLm
  have hV : 0<V := positive_trace hT hn
  have hσ : 0≤σ := norm_nonneg _
  have hx : 0<x := add_pos_of_pos_of_nonneg hL0 (log_nonneg (by norm_num))
  have hx' : x≤2*L := by dsimp [x];linarith [(le_max_right M (log 2)).trans hL]
  have hnoise : σ*x≤w^2*V := by
    change 2/w^2*(L*σ)≤V at hlarge
    have := (div_le_iff₀ (sq_pos_of_pos hw)).mp
      (show 2*(L*σ)/w^2≤V by convert hlarge using 1;ring)
    nlinarith [mul_le_mul_of_nonneg_left hx' hσ]
  have hsqrt : √(V*σ*x)≤w*V := by
    apply (sqrt_le_iff).mpr
    exact ⟨mul_nonneg hw.le hV.le,by nlinarith only [mul_le_mul_of_nonneg_left hnoise hV.le]⟩
  have hdiff : C.trace≤V-α*V := by
    have htr := congrArg Matrix.trace hT'
    rw [Matrix.trace_add] at htr
    change C.trace≤T.trace-α*T.trace
    linarith
  have hgainB : C.trace+28*(√(V*σ*x)+σ*x)≤a*V := by
    have hw2 := mul_le_mul_of_nonneg_left hw' hw.le
    have hcost : 28*(w+w^2)≤α/2 := by dsimp [w] at hw2 ⊢;nlinarith
    nlinarith only [hsqrt,hnoise,hdiff,mul_le_mul_of_nonneg_right hcost hV.le,
      show a=1-α/2 from rfl,show a*V=(1-α/2)*V from rfl]
  let q := normQuantile 0 T L
  have hq : 0≤q := center_norm_nonneg hT hL0
  have hq' : b*V≤q^2 := by
    obtain ⟨_,_,_,_,_,htr,_,_⟩ := center_calibration hT hn hL0
    have hl := (H (0 : E i) hT hn hLm).1
    rw [show q=√(squareQuantile 0 T L) from normQuantile_eq_sqrt _ hT hn hL0,
      sq_sqrt (squareQuantile_nonneg _ hT hn hL0)]
    exact (mul_le_mul_of_nonneg_left htr hb.le).trans hl
  have hcal : a*V≤(c*q)^2 := by
    have he : a/b*b=a := div_mul_cancel₀ _ hb.ne'
    have hh := mul_le_mul_of_nonneg_left hq' (div_pos ha hb).le
    rw [← mul_assoc,he] at hh
    simpa only [c,mul_pow,sq_sqrt (div_pos ha hb).le] using hh
  have hW := finite_envelope hC K hL0
  dsimp only at hW
  rw [← hT'] at hW
  have hreal := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW) ENNReal.ofReal_ne_top).mpr hW
  rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hreal
  exact hreal.trans ((sqrt_le_iff).mpr ⟨mul_nonneg hc.le hq,hgainB.trans hcal⟩)

end
end ConfidenceBalls.TraceCriterion
