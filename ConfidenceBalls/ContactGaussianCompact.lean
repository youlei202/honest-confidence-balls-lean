module

public import ConfidenceBalls.ContactGaussianSublevels
public import ConfidenceBalls.MultiGaussianFaceCompact

/-! Compactness at contact: Gaussian realizations bound both diagnostic
coordinate lengths, the noncentrality and the determinant away from zero. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

theorem rank_realized_explicit (a : η) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (e : ι→ℝ) :
    let k:=rankRoot τ b G H e
    let T:=(dualPrecision τ b k H (G⁻¹*ᵥe))⁻¹
    let q:=k⁻¹ • (H*ᵥ(G⁻¹*ᵥe))
    T.PosDef ∧ H=tiltedDiagnostic τ b T q ∧
      τ*divergence G T+b*Gram.loss G⁻¹ (q-e)/2=rankRate η τ G e b H := by
  let k:=rankRoot τ b G H e
  have ⟨hk,he⟩:=positiveRoot_spec hτ hb (Gram.loss_nonneg hH.posSemidef (G⁻¹*ᵥe))
  let p:=G⁻¹*ᵥe
  let W:=dualPrecision τ b k H p
  let A:=dualNormal G W
  let T:=W⁻¹
  let q:=tiltedMean G T e
  have hW : W.PosDef:=dual_precision_pos hτ hb hk hH p
  have hi : G⁻¹-(2*(1:ℝ)) • A=W:=dualNormal_domain G W
  have hT : tiltedCov G A 1=T:=congrArg (fun Z : Matrix ι ι ℝ=>Z⁻¹) hi
  have hcov : H=tiltedDiagnostic τ b T q:=(diagnostic_solution hτ hb hk hH p he).1
  have hs:=attained_cumulant hG (hi.symm ▸ hW : (G⁻¹-(2*(1:ℝ)) • A).PosDef) τ b e
  dsimp only at hs
  rw [hT,one_mul] at hs
  change (A*tiltedDiagnostic τ b T q).trace-(τ*divergence G T+b*Gram.loss G⁻¹ (q-e)/2)=_ at hs
  have hr:=(rank_support_at a hG hH hτ hb hk e he).1
  change rankRate η τ G e b H=(A*H).trace-(τ*centralCoeff G T+b*biasCoeff G T e) at hr
  rw [← hcov] at hs
  have hx : H*ᵥp=k • q := (diagnostic_solution hτ hb hk hH p he).2.1
  have hq : k⁻¹ • (H*ᵥp)=q := by rw [hx,smul_smul,inv_mul_cancel₀ (show k≠0 from hk.ne'),one_smul]
  change T.PosDef ∧ H=tiltedDiagnostic τ b T (k⁻¹ • (H*ᵥp)) ∧ _
  rw [hq]
  exact ⟨hW.inv,hcov,by linarith⟩

theorem rank_realized (a : η) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (e : ι→ℝ) :
    ∃ T : Matrix ι ι ℝ, ∃ q : ι→ℝ, T.PosDef ∧ H=tiltedDiagnostic τ b T q ∧
      τ*divergence G T+b*Gram.loss G⁻¹ (q-e)/2=rankRate η τ G e b H :=
  ⟨_,_,rank_realized_explicit a hG hH hτ hb e⟩

theorem coordinate_loss {G : Matrix ι ι ℝ} (hG : G.PosDef) (x : ι→ℝ) (i : ι) :
    (x i)^2≤G i i*Gram.loss G⁻¹ x := by
  have h:=hG.star_dotProduct_mulVec_mul_le (Pi.single i 1) (G⁻¹*ᵥx)
  simp only [star_trivial,Gram.solve hG,single_one_dotProduct,mulVec_single_one,Matrix.col_apply] at h
  rw [dotProduct_comm (G⁻¹*ᵥx)] at h
  simpa only [sq,Gram.loss] using h

theorem det_spike {T : Matrix ι ι ℝ} (hT : T.PosDef) {b : ℝ} (hb : 0≤b) (q : ι→ℝ) :
    T.det≤(spike b q+T).det := by
  let v:=T⁻¹*ᵥ(b • q)
  have he : T*(1+vecMulVec v q)=spike b q+T := by
    rw [Matrix.mul_add,mul_one,mul_vecMulVec,show T*ᵥv=b • q from Gram.solve hT _,smul_vecMulVec,add_comm]
    rfl
  rw [← he,det_mul,vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow]
  have hq : 0≤q ⬝ᵥ v := by
    change 0≤q ⬝ᵥ T⁻¹ *ᵥ (b • q)
    rw [mulVec_smul,dotProduct_smul,smul_eq_mul]
    exact mul_nonneg hb (Gram.loss_nonneg hT.inv.posSemidef _)
  nlinarith only [mul_nonneg hT.det_pos.le hq]

theorem central_bounds {G : Matrix ι ι ℝ} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ) :
    ∃ R : ℝ, ∃ m>0, ∀ T : Matrix ι ι ℝ, T.PosDef → τ*divergence G T≤1 →
      T.trace≤R ∧ m≤(τ • T).det := by
  obtain ⟨V,hV,R,hw⟩:=trace_witness hG (1/τ)
  let m:=τ^(Fintype.card ι)*exp (log G.det-(Fintype.card ι:ℝ)-2/τ)
  refine ⟨R,m,by dsimp [m];positivity,?_⟩
  intro T hT hh
  have he : divergence G T≤1/τ := (le_div_iff₀ hτ).mpr (by linarith)
  have ht : 0≤(G⁻¹*T).trace := by
    obtain ⟨F,_,hF⟩:=factor_of_posDef hT
    have hc:=TraceGaussian.cov_image Fᵀ hG.inv.posSemidef
    rw [transpose_transpose] at hc
    rw [← hF,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
    exact hc.trace_nonneg
  constructor
  · by_contra! h
    exact (hw T h).not_ge ((score_le_rate hV hT).trans he)
  · rw [det_smul]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hτ.le _)
    apply (le_log_iff_exp_le hT.det_pos).mp
    unfold divergence at he
    linarith only [he,ht,show 2/τ=2*(1/τ) by ring]

theorem rank_bounds (a : η) {G : Matrix ι ι ℝ} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ)
    {R m : ℝ} (hp : ∀ T : Matrix ι ι ℝ, T.PosDef → τ*divergence G T≤1 → T.trace≤R ∧ m≤(τ • T).det)
    {H : Matrix ι ι ℝ} (hH : H.PosDef) {b : ℝ} (hb : 0≤b) (e : ι→ℝ) (h : rankRate η τ G e b H≤1) :
    m≤H.det ∧ (∀i,e i=0→H i i≤τ*R+2*G i i) ∧ (∀i,e i=1→b≤2*H i i+4*G i i) := by
  obtain ⟨T,q,hT,hE,hC⟩:=rank_realized a hG hH hτ hb e
  have hc:=hC.le.trans h
  have hR:=hp T hT (by linarith only [hc,mul_nonneg hb (Gram.loss_nonneg hG.inv.posSemidef (q-e))])
  have hq : b*Gram.loss G⁻¹ (q-e)≤2 := by linarith only [hc,mul_nonneg hτ.le (divergence_nonneg hG hT)]
  have he (i : ι) : b*(q i-e i)^2≤2*G i i := by
    have h₁:=mul_le_mul_of_nonneg_left (coordinate_loss hG (q-e) i) hb
    have h₂:=mul_le_mul_of_nonneg_left hq (hG.posSemidef.diag_nonneg (i := i))
    change b*(q i-e i)^2≤_ at h₁
    nlinarith only [h₁,h₂]
  have ht (i : ι) : T i i≤R := (show T i i≤T.trace from Finset.single_le_sum (f := fun j=>T j j)
    (fun j _=>hT.posSemidef.diag_nonneg (i := j)) (Finset.mem_univ _)).trans hR.1
  have hd (i : ι) : H i i=b*(q i)^2+τ*T i i := by rw [hE];change b*(q i*q i)+τ*T i i=_;ring
  refine ⟨hE ▸ hR.2.trans (det_spike (hT.smul hτ) hb q),?_,?_⟩
  · intro j hj
    have h₁:=he j
    rw [hj,sub_zero] at h₁
    rw [hd];linarith only [h₁,mul_le_mul_of_nonneg_left (ht j) hτ.le]
  · intro j hj
    have h₁:=he j
    rw [hj] at h₁
    rw [hd]
    nlinarith only [h₁,mul_nonneg hb (sq_nonneg (2*q j-1)),mul_nonneg hτ.le (hT.posSemidef.diag_nonneg (i := j))]

end
end ConfidenceBalls.Contact
