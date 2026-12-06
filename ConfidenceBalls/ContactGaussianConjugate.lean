module

public import ConfidenceBalls.ContactGaussianDomination
public import ConfidenceBalls.MultiGaussianRate

/-! The Gaussian cumulant is attained against an explicit covariance and mean
factor in the diagnostic variational problem. The identity also applies to a
negative support normal of the competing face. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι ρ η : Type*} [Fintype ι] [Fintype ρ] [Fintype η]
  [DecidableEq ι] [DecidableEq ρ] [DecidableEq η]

def centralCoeff (G T : Matrix ι ι ℝ) := (log T.det-log G.det)/2

def biasCoeff (G T : Matrix ι ι ℝ) (e : ι→ℝ) :=
  (Gram.loss T⁻¹ (tiltedMean G T e)-Gram.loss G⁻¹ e)/2

def rankMeans (u : ρ→ℝ) (e : ι→ℝ) : Matrix ρ ι ℝ := fun r=>u r • e

def spike (b : ℝ) (e : ι→ℝ) := b • vecMulVec e e

def factorAt (a : η) (b : ℝ) (e : ι→ℝ) : Matrix η ι ℝ := fun r=>if r=a then √b • e else 0

def factorLoss (G : Matrix ι ι ℝ) (Y M : Matrix η ι ℝ) :=
  (∑r,Gram.loss G⁻¹ ((Y-M) r))/2

/-- Fixed-direction, fixed squared-length Gaussian diagnostic cost, using the
same shifted-factor acceptance problem as the Gaussian orbit experiment. -/
def rankRate (η : Type*) [Fintype η] (τ : ℝ) (G : Matrix ι ι ℝ) (e : ι→ℝ)
    (b : ℝ) (H : Matrix ι ι ℝ) :=
  sInf {z : ℝ | orbitAccept η G τ z H (spike b e)}

/-- Competing diagnostic face after minimizing over all nonnegative squared
lengths of its free column. -/
def freeRate (η : Type*) [Fintype η] (τ : ℝ) (G : Matrix ι ι ℝ) (e : ι→ℝ) (H : Matrix ι ι ℝ) :=
  sInf {z : ℝ | ∃ b≥0, orbitAccept η G τ z H (spike b e)}

omit [DecidableEq ι] in
theorem loss_smul (C : Matrix ι ι ℝ) (x : ι→ℝ) (a : ℝ) :
    Gram.loss C (a • x)=a^2*Gram.loss C x := by
  simp only [Gram.loss,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul];ring

omit [DecidableEq ρ] in
theorem rank_cumulant (G T : Matrix ι ι ℝ) (e : ι→ℝ) (u : ρ→ℝ) :
    cumulant G T (rankMeans u e)=(Fintype.card ρ:ℝ)*centralCoeff G T+
      GaussianNorm.normSq u*biasCoeff G T e := by
  have he (r : ρ) : rowCumulant G T (rankMeans u e r)=
      centralCoeff G T+(u r)^2*biasCoeff G T e := by
    unfold rankMeans rowCumulant centralCoeff biasCoeff tiltedMean
    rw [mulVec_smul,mulVec_smul,loss_smul,loss_smul];ring
  simp only [cumulant,he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Finset.sum_mul,GaussianNorm.normSq]

omit [Fintype ι] [DecidableEq ι] in
theorem factorAt_gram (a : η) {b : ℝ} (hb : 0≤b) (e : ι→ℝ) :
    (factorAt a b e)ᵀ*factorAt a b e=spike b e := by
  ext i j
  change (∑r,(factorAt a b e) r i*(factorAt a b e) r j)=b*(e i*e j)
  rw [Finset.sum_eq_single a]
  · simp [factorAt];linear_combination (e i*e j)*(sq_sqrt hb)
  · intro r _ hr;simp [factorAt,hr]
  · simp

omit [DecidableEq ι] in
theorem factorAt_diff (a : η) {b : ℝ} (hb : 0≤b) (G : Matrix ι ι ℝ) (q e : ι→ℝ) :
    (∑r, Gram.loss G ((factorAt a b q-factorAt a b e) r))=b*Gram.loss G (q-e) := by
  rw [Finset.sum_eq_single a]
  · change Gram.loss G (factorAt a b q a-factorAt a b e a)=_
    simp only [factorAt,ite_true,← smul_sub,loss_smul,sq_sqrt hb]
  · intro r _ hr
    change Gram.loss G (factorAt a b q r-factorAt a b e r)=0
    simp [factorAt,hr,Gram.loss]
  · simp

omit [DecidableEq η] in
theorem accepted_nonneg {τ z : ℝ} {G H B : Matrix ι ι ℝ} (hτ : 0<τ) (hG : G.PosDef)
    (hz : orbitAccept η G τ z H B) : 0≤z := by
  obtain ⟨T,Y,M,hT,_,_,hh⟩:=hz
  exact le_trans (add_nonneg (cost_nonneg hG hT hτ)
    (div_nonneg (Finset.sum_nonneg fun _ _=>Gram.loss_nonneg hG.inv.posSemidef _) (by norm_num))) hh

def tiltedDiagnostic (τ b : ℝ) (T : Matrix ι ι ℝ) (q : ι→ℝ) := spike b q + τ • T

omit [Fintype ι] [DecidableEq ι] in
theorem tiltedDiagnostic_posDef {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b)
    {T : Matrix ι ι ℝ} (hT : T.PosDef) (q : ι→ℝ) : (tiltedDiagnostic τ b T q).PosDef := by
  have hq : (vecMulVec q q).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star q
  change (b • vecMulVec q q+τ • T).PosDef
  rw [add_comm];exact (hT.smul hτ).add_posSemidef (hq.smul hb)

theorem tiltedDiagnostic_cost (a : η) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b)
    {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) (e q : ι→ℝ) :
    let H:=tiltedDiagnostic τ b T q
    let z:=τ*divergence G T+b*Gram.loss G⁻¹ (q-e)/2
    rankRate η τ G e b H≤z ∧ freeRate η τ G e H≤z := by
  let z:=τ*divergence G T+b*Gram.loss G⁻¹ (q-e)/2
  have ha : orbitAccept η G τ z (tiltedDiagnostic τ b T q) (spike b e) := by
    refine ⟨τ • T,factorAt a b q,factorAt a b e,hT.smul hτ,?_,factorAt_gram a hb e,?_⟩
    · rw [factorAt_gram a hb];rfl
    · rw [cost_scale hT hτ,factorAt_diff a hb]
  constructor
  · exact csInf_le ⟨0,fun _ hg=>accepted_nonneg hτ hG hg⟩ ha
  · apply csInf_le _ (show ∃b≥0,orbitAccept η G τ z (tiltedDiagnostic τ _ T q) (spike b e) from ⟨b,hb,ha⟩)
    exact ⟨0,fun _ ⟨_,_,hg⟩=>accepted_nonneg hτ hG hg⟩

omit [DecidableEq ι] in
theorem tilt_trace (A T : Matrix ι ι ℝ) (τ b : ℝ) (q : ι→ℝ) :
    (A*tiltedDiagnostic τ b T q).trace=b*Gram.loss A q+τ*(A*T).trace := by
  rw [tiltedDiagnostic,spike,Matrix.mul_add,trace_add,Matrix.mul_smul,trace_smul,Matrix.mul_smul,trace_smul,
    mul_vecMulVec,trace_vecMulVec,dotProduct_comm];rfl

theorem attained_cumulant {G A : Matrix ι ι ℝ} {s : ℝ} (hG : G.PosDef)
    (hP : (G⁻¹-(2*s) • A).PosDef) (τ b : ℝ) (e : ι→ℝ) :
    let T:=tiltedCov G A s
    let q:=tiltedMean G T e
    s*(A*tiltedDiagnostic τ b T q).trace -
      (τ*divergence G T+b*Gram.loss G⁻¹ (q-e)/2)=
      τ*centralCoeff G T+b*biasCoeff G T e := by
  let T:=tiltedCov G A s
  let q:=tiltedMean G T e
  have hT : T.PosDef := hP.inv
  have hTi : T⁻¹=G⁻¹-(2*s) • A := Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne')
  have ht:=congrArg Matrix.trace (Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hT.det_pos.ne'))
  rw [hTi,Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,trace_one] at ht
  have h0 : s*(A*T).trace-divergence G T=centralCoeff G T := by
    unfold divergence centralCoeff;linarith
  have hq : q ⬝ᵥ G⁻¹ *ᵥ e=Gram.loss T⁻¹ q := by
    change q ⬝ᵥ G⁻¹ *ᵥ e=q ⬝ᵥ T⁻¹ *ᵥ tiltedMean G T e
    rw [solve_tiltedMean hT]
  have hq' : Gram.loss T⁻¹ q=Gram.loss G⁻¹ q-(2*s)*Gram.loss A q := by
    rw [hTi];simp [Gram.loss,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_smul,dotProduct_sub]
  have h1 : s*Gram.loss A q-Gram.loss G⁻¹ (q-e)/2=biasCoeff G T e := by
    rw [loss_subtract hG.inv.isHermitian.isSymm,hq,biasCoeff]
    change _ = (Gram.loss T⁻¹ q-Gram.loss G⁻¹ e)/2
    linarith
  change s*(A*tiltedDiagnostic τ b T q).trace-_=_
  rw [tilt_trace]
  linear_combination τ*h0+b*h1

end
end ConfidenceBalls.Contact
