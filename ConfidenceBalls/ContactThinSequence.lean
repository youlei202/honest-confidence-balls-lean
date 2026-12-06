module

public import ConfidenceBalls.ContactThinMatrix
public import ConfidenceBalls.SingleLowerNorm

/-! A single pair of geometric bounds on observable thin boxes when
the diagnostic covariance, testing normal and dimension ratio converge. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

def thinDegrees (d : ℕ) : Prop:=∃ k : ℕ,d=k+1 ∧ 2<k ∧ 2*thinWidth≤√(k:ℝ)

theorem eventually_thinDegrees (d : ℕ→ℕ) (hd : Tendsto (fun n=>(d n:ℝ)) atTop atTop) :
    ∀ᶠ n in atTop,thinDegrees (d n) := by
  have ht:=hd.atTop_add (tendsto_const_nhds (x:=(-1:ℝ)))
  have hs:=(tendsto_sqrt_atTop.comp ht).eventually_ge_atTop (2*thinWidth)
  filter_upwards [hd.eventually_gt_atTop 4,hs] with n hn h
  rcases H:d n with _|k
  · rw [H] at hn;norm_num at hn
  · change 2*thinWidth≤√((d n:ℝ)+ -1) at h
    rw [H,Nat.cast_succ,add_neg_cancel_right] at h
    exact ⟨k,rfl,by rw [H,Nat.cast_succ] at hn;exact_mod_cast (show (2:ℝ)<(k:ℝ) by linarith),h⟩

theorem unscaled_mass_real (d : ℕ) (hd : thinDegrees d) {Q A : ScoreMatrix} (hQ : Q.PosDef) (hA : A.IsSymm) (ha : A≠0) :
    pairMass/√(d:ℝ)≤(rows (Fin d) Q).real (unscaledBox d Q A) := by
  obtain ⟨k,rfl,hk,hs⟩:=hd
  have h:=ENNReal.toReal_mono (measure_ne_top _ _) (unscaled_box_mass hk hs hQ hA ha)
  rw [ENNReal.toReal_ofReal (div_nonneg pairMass_pos.le (sqrt_nonneg _))] at h
  apply le_trans _ h
  exact div_le_div_of_nonneg_left pairMass_pos.le (sqrt_pos.mpr (by exact_mod_cast (show 0<k by omega)))
    (sqrt_le_sqrt (by push_cast;linarith))

theorem rescale_thin_box {d : ℕ} {L v : ℝ} (hL : 0<L) (hd : (d:ℝ)=v*L) (Q A : ScoreMatrix)
    (X : Fin d→Fin 2→ℝ) (hx : X∈unscaledBox d Q A) :
    |(A*(scaledGram L X-v•Q)).trace|≤√(scoreEnergy Q A)/L ∧
      ∀i j, |(scaledGram L X-v•Q) i j|≤(4*Q.trace*pairWidth)*(√v)/√L := by
  let T:=scatter X-(d:ℝ)•Q
  have hT : scaledGram L X-v•Q=L⁻¹•T:=by
    simp only [T,smul_sub,smul_smul,scaledGram,hd];rw [show L⁻¹*(v*L)=v by field_simp]
  rw [hT,Matrix.mul_smul,trace_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hL)]
  constructor
  · exact (mul_le_mul_of_nonneg_left hx.1 (inv_nonneg.mpr hL.le)).trans_eq (by ring)
  · intro i j
    rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hL)]
    apply (mul_le_mul_of_nonneg_left (hx.2 i j) (inv_nonneg.mpr hL.le)).trans_eq
    rw [hd,sqrt_mul' _ hL.le];have hroot:=sqrt_pos.mpr hL
    field_simp;linear_combination Q.trace*pairWidth*√v*(sq_sqrt hL.le)

def ThinEvent (d : ℕ) (L v : ℝ) (Q A : ScoreMatrix) (C : ℝ) : Prop :=
  (C*√L)⁻¹≤(rows (Fin d) Q).real (unscaledBox d Q A) ∧ ∀X∈unscaledBox d Q A,
      |(A*(scaledGram L X-v•Q)).trace|≤C/L ∧ ∀i j, |(scaledGram L X-v•Q) i j|≤C/√L

theorem uniform_thin_boxes (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {Q A : ℕ→ScoreMatrix} {F U : ScoreMatrix}
    (hQ : Tendsto Q atTop (𝓝 F)) (hA : Tendsto A atTop (𝓝 U))
    (hdom : ∀ᶠ n in atTop,(Q n).PosDef ∧ (A n).IsSymm ∧ A n≠0) :
    ∃C≥1,∀ᶠ n in atTop,ThinEvent (d n) (L n) ((d n:ℝ)/L n) (Q n) (A n) C := by
  let v n:=(d n:ℝ)/L n
  let E:=√(scoreEnergy F U)+1
  let B:=4*F.trace*pairWidth*√τ+1
  let S:=√τ+1
  let C:=max 1 (max E (max B (S/pairMass)))
  have h1 : 1≤C:=le_max_left ..
  have hE : E≤C:=(le_max_left ..).trans (le_max_right ..)
  have hB : B≤C:=(le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hS : S/pairMass≤C:=(le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have econt : Tendsto (fun n=>√(scoreEnergy (Q n) (A n))) atTop (𝓝 (√(scoreEnergy F U))):=by
    exact (continuous_sqrt.continuousAt.tendsto.comp (continuous_id.matrix_trace.continuousAt.tendsto.comp (((hA.mul hQ).mul hA).mul hQ)))
  have sv : Tendsto (fun n=>√(v n)) atTop (𝓝 (√τ)):=continuous_sqrt.continuousAt.tendsto.comp hv
  have fq : Tendsto (fun n=>(Q n).trace) atTop (𝓝 F.trace):=continuous_id.matrix_trace.continuousAt.tendsto.comp hQ
  have bc : Tendsto (fun n=>4*(Q n).trace*pairWidth*√(v n)) atTop (𝓝 (4*F.trace*pairWidth*√τ)):=((fq.const_mul 4).mul_const pairWidth).mul sv
  have hd:=SingleLower.dimension_tendsto d L hτ hL hv
  refine ⟨C,h1,?_⟩
  filter_upwards [eventually_thinDegrees d hd,hL.eventually_gt_atTop 0,hv.eventually (lt_mem_nhds hτ),hdom,
    econt.eventually (ge_mem_nhds (show √(scoreEnergy F U)<E by dsimp [E];linarith)),
    bc.eventually (ge_mem_nhds (show 4*F.trace*pairWidth*√τ<B by dsimp [B];linarith)),
    sv.eventually (ge_mem_nhds (show √τ<S by dsimp [S];linarith))] with n hn hl hvn dom en bn sn
  have de : (d n:ℝ)=v n*L n:=(div_mul_cancel₀ _ hl.ne').symm
  have hcv : √(v n)≤C*pairMass:=sn.trans ((div_le_iff₀ pairMass_pos).mp hS)
  refine ⟨?_,fun X hx=>?_⟩
  · apply le_trans _ (unscaled_mass_real (d n) hn dom.1 dom.2.1 dom.2.2)
    rw [de,sqrt_mul hvn.le,←one_div]
    apply (div_le_div_iff₀ (mul_pos (zero_lt_one.trans_le h1) (sqrt_pos.mpr hl)) (mul_pos (sqrt_pos.mpr hvn) (sqrt_pos.mpr hl))).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hcv (sqrt_nonneg (L n))]
  · have hh:=rescale_thin_box hl de (Q n) (A n) X hx
    exact ⟨hh.1.trans (div_le_div_of_nonneg_right (en.trans hE) hl.le),
      fun i j=>(hh.2 i j).trans (div_le_div_of_nonneg_right (bn.trans hB) (sqrt_nonneg _))⟩

end
end ConfidenceBalls.Contact
