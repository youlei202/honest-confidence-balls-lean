module

public import ConfidenceBalls.GaussianOrbitPaper

/-! A rank-one covariance tilt spends the central Gaussian tail budget
entirely in one trusted coordinate. The other coordinates retain their
conditional Gaussian law given that coordinate. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coordinateTilt (G : Matrix ι ι ℝ) (j : ι) (v : ℝ) :=
  G+((v-1)/G j j)•vecMulVec (fun i=>G i j) (fun i=>G i j)

omit [Fintype ι] [DecidableEq ι] in
theorem coordinate_tilt_pos {G : Matrix ι ι ℝ} (hG : G.PosDef) (j : ι) {v : ℝ} (hv : 1≤v) :
    (coordinateTilt G j v).PosDef := by
  apply hG.add_posSemidef
  apply Matrix.PosSemidef.smul _ (div_nonneg (sub_nonneg.mpr hv) hG.diag_pos.le)
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (fun i=>G i j)

theorem coordinate_tilt_divergence {G : Matrix ι ι ℝ} (hG : G.PosDef) (j : ι) {v : ℝ} (hv : 0<v) :
    divergence G (coordinateTilt G j v)=(v-1-log v)/2 := by
  let e : ι→ℝ:=Pi.single j 1
  let u (i : ι):=G i j
  let a:=(v-1)/G j j
  have E : G*ᵥe=u:=by change G*ᵥ(Pi.single j 1)=u;rw [Matrix.mulVec_single_one];rfl
  have ha : a*G j j=v-1:=div_mul_cancel₀ _ (hG.diag_pos (i:=j)).ne'
  let W:=1+vecMulVec (a•e) u
  have hw : G*W=coordinateTilt G j v:=by
    change G*(1+vecMulVec (a•e) u)=G+a•vecMulVec u u
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_vecMulVec,Matrix.mulVec_smul,E,Matrix.smul_vecMulVec]
  have hdot : u ⬝ᵥ (a•e)=v-1:=by simp only [dotProduct_smul,smul_eq_mul,e,dotProduct_single_one];exact ha
  have hdet : W.det=v:=by
    dsimp only [W];rw [vecMulVec_eq Unit,Matrix.det_one_add_replicateCol_mul_replicateRow,hdot];ring
  have htr : W.trace=(Fintype.card ι:ℝ)+(v-1):=by
    rw [show W=1+vecMulVec (a•e) u from rfl,Matrix.trace_add,Matrix.trace_one,Matrix.trace_vecMulVec,dotProduct_comm,hdot]
  rw [divergence,← hw,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
    Matrix.one_mul,htr,Matrix.det_mul,hdet,log_mul hG.det_pos.ne' hv.ne']
  ring

theorem unit_tilt_budget {G : Matrix ι ι ℝ} (hG : G.PosDef) (j : ι) {τ : ℝ} (hτ : 0<τ) :
    wishartCost τ G (τ•coordinateTilt G j (Radial.upperParam τ 0 1))=1 := by
  let v:=Radial.upperParam τ 0 1
  have hv:=Radial.upper_spec hτ (k:=0) le_rfl (u:=1) zero_lt_one
  change 1<v ∧ Radial.energy τ 0 v=2*1 at hv
  rw [cost_scale (coordinate_tilt_pos hG j hv.1.le) hτ,coordinate_tilt_divergence hG j (zero_lt_one.trans hv.1)]
  have he:=hv.2
  simp only [Radial.energy,zero_mul,add_zero] at he
  change τ*((v-1-log v)/2)=1
  linarith

end
end ConfidenceBalls.MultiFace
