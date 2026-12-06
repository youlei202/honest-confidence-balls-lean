module

public import ConfidenceBalls.ContactAngularIntegral
public import ConfidenceBalls.GaussianOrbitReference
public import ConfidenceBalls.ContactGaussianTheorem

/-! A uniform width guarantee on the exact bias sphere bounds the
spherical mixture of the actual noncentral diagnostic distributions.
The comparison refers to arbitrary measurable tests of all the
diagnostic data. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

def centralLog (d : ℝ) (Q G H : Matrix ι ι ℝ) :=
  (d*(log Q.det-log G.det)-((G⁻¹-Q⁻¹)*H).trace)/2

def shellProjection (G : Matrix ι ι ℝ) (e : ι→ℝ) (X : ρ→ι→ℝ):=Matrix.of X *ᵥ (G⁻¹*ᵥe)

omit [DecidableEq ρ] in
theorem shell_score (Q : Matrix ι ι ℝ) {G : Matrix ι ι ℝ} (hG : G.PosDef)
    (e : ι→ℝ) (u : ρ→ℝ) (X : ρ→ι→ℝ) :
    (∑j,shiftedScore Q G 0 (rankMeans u e j) (X j))=
      centralLog (Fintype.card ρ) Q G (scatter X)-GaussianNorm.normSq u*Gram.loss G⁻¹ e/2+shellProjection G e X ⬝ᵥ u := by
  let g:=Gram.loss G⁻¹ e
  have he (j : ρ) : shiftedScore Q G 0 (rankMeans u e j) (X j)=
      (log Q.det-log G.det-Gram.loss (G⁻¹-Q⁻¹) (X j))/2-(u j)^2*g/2+(shellProjection G e X j)*(u j):=by
    rw [shiftedScore,sub_zero,loss_subtract hG.inv.isHermitian.isSymm]
    simp only [rankMeans,Gram.loss,Matrix.sub_mulVec,
      Matrix.mulVec_smul,dotProduct_sub,dotProduct_smul,smul_dotProduct,smul_eq_mul]
    change _=(_-(_-_))/2- (u j)^2*(e ⬝ᵥ G⁻¹*ᵥe)/2+(X j ⬝ᵥ G⁻¹*ᵥe)*u j
    ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [centralLog,trace_scatter]
  unfold GaussianNorm.normSq dotProduct g;ring

theorem norm_ae_positive {k : ℕ} [NeZero k] :
    ∀ᵐ z ∂GaussianNorm.law (0:Fin k→ℝ),0<GaussianNorm.normSq z := by
  let _ : NullSingletonClass (gaussianReal (0:ℝ) 1):=nullSingletonClass_gaussianReal one_ne_zero
  have h:=Measure.ae_eval_ne (fun _ : Fin k=>gaussianReal 0 1) (0:Fin k) 0
  filter_upwards [h] with z hz
  exact (sq_pos_of_ne_zero hz).trans_le (Finset.single_le_sum (f:=fun i=>(z i)^2) (fun i _=>sq_nonneg _) (Finset.mem_univ _))

omit [DecidableEq ρ] in
theorem sphere_vector {z : ρ→ℝ} (hz : 0<GaussianNorm.normSq z) (R : ℝ) :
    GaussianNorm.normSq ((R/√(GaussianNorm.normSq z)) • z)=R^2 := by
  unfold GaussianNorm.normSq at hz ⊢
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum,div_pow,sq_sqrt hz.le]
  exact div_mul_cancel₀ _ hz.ne'

theorem averaged_shell {d : ℕ} [NeZero d] {Q G : Matrix ι ι ℝ} (hQ : Q.PosDef) (hG : G.PosDef)
    (e : ι→ℝ) (R : ℝ) (f : (Fin d→ι→ℝ)→ℝ≥0∞) (hf : Measurable f) {δ : ℝ≥0∞}
    (htest : ∀u : Fin d→ℝ,GaussianNorm.normSq u=R^2 → (∫⁻X,f X ∂observed G (rankMeans u e))≤δ) :
    (∫⁻X, (∫⁻z,SingleLower.ee (R*(shellProjection G e X ⬝ᵥ z)/√(GaussianNorm.normSq z)) ∂GaussianNorm.law (0:Fin d→ℝ))*
        SingleLower.ee (centralLog (d:ℝ) Q G (scatter X)-R^2*Gram.loss G⁻¹ e/2)*f X ∂rows (Fin d) Q)≤δ := by
  let μ:=GaussianNorm.law (0:Fin d→ℝ)
  let ν:=rows (Fin d) Q
  let A (X : Fin d→ι→ℝ):=centralLog (d:ℝ) Q G (scatter X)-R^2*Gram.loss G⁻¹ e/2
  let ψ (z : Fin d→ℝ) (X : Fin d→ι→ℝ):=R*(shellProjection G e X ⬝ᵥ z)/√(GaussianNorm.normSq z)
  let h (z : Fin d→ℝ) (X : Fin d→ι→ℝ):=SingleLower.ee (ψ z X)*(SingleLower.ee (A X)*f X)
  have mA : Measurable A:=by unfold A centralLog Matrix.trace; simp only [Matrix.diag_apply,Matrix.mul_apply,scatter_entry];fun_prop
  have mψ : Measurable (Function.uncurry ψ):=by unfold ψ Function.uncurry shellProjection GaussianNorm.normSq Matrix.mulVec dotProduct;fun_prop
  have mh : Measurable (Function.uncurry h):=by
    exact (mψ.exp.ennreal_ofReal).mul ((mA.comp measurable_snd).exp.ennreal_ofReal.mul (hf.comp measurable_snd))
  have hs : shiftedRows Q (0 : Matrix (Fin d) ι ℝ)=ν:=by
    change Measure.pi _=Measure.pi _;congr 1;funext r;change (MultiGaussian.row Q).map (fun x=>(0:ι→ℝ)+x)=MultiGaussian.row Q;simp
  have hcap : ∀ᵐ z ∂μ,(∫⁻X,h z X ∂ν)≤δ:=by
    filter_upwards [norm_ae_positive (k:=d)] with z hz
    let u:=(R/√(GaussianNorm.normSq z)) • z
    have hu:=sphere_vector hz R
    have hw:=htest u hu
    have hchange:=sum_change hQ hG (0 : Matrix (Fin d) ι ℝ) (rankMeans u e)
    rw [hs,shiftedRows_eq_observed G] at hchange
    rw [←hchange,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf] at hw
    apply le_trans _ hw
    apply lintegral_mono;intro X
    change _≤ENNReal.ofReal (exp (∑ r,shiftedScore Q G 0 (rankMeans u e r) (X r)))*f X
    rw [shell_score Q hG,Fintype.card_fin,show GaussianNorm.normSq u=R^2 from hu]
    have hx : shellProjection G e X ⬝ᵥ u=ψ z X:=by dsimp only [u,ψ];rw [dotProduct_smul,smul_eq_mul];ring
    rw [hx];change _≤SingleLower.ee (A X+ψ z X)*f X
    rw [SingleLower.ee_add];dsimp only [h];exact le_of_eq (by ac_rfl)
  change (∫⁻X, (∫⁻z,SingleLower.ee (ψ z X) ∂μ)*SingleLower.ee (A X)*f X ∂ν)≤δ
  have he (X) : (∫⁻z,SingleLower.ee (ψ z X) ∂μ)*SingleLower.ee (A X)*f X=∫⁻z,h z X ∂μ:=by
    rw [mul_assoc,←lintegral_mul_const _ (show Measurable (fun z=>SingleLower.ee (ψ z X)) from (mψ.comp (measurable_id.prodMk measurable_const)).exp.ennreal_ofReal)]
  simp_rw [he]
  rw [lintegral_lintegral_swap (by exact (mh.comp measurable_swap).aemeasurable)]
  exact (lintegral_mono_ae hcap).trans_eq (by simp)

end
end ConfidenceBalls.Contact
