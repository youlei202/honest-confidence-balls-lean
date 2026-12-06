module

public import ConfidenceBalls.ContactShellTangent

/-! Domination of all measurable bounded width tests on an observable
set by their worst rejection probability on the prescribed sphere. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem scatter_signal {d : ℕ} (G : Matrix ι ι ℝ) (e : ι→ℝ) (X : Fin d→ι→ℝ) :
    GaussianNorm.normSq (shellProjection G e X)=signal G (scatter X) e := by
  let p:=G⁻¹*ᵥe
  change _=p ⬝ᵥ (scatter X*ᵥp)
  rw [scatter_matrix,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  change GaussianNorm.normSq (shellProjection G e X)=shellProjection G e X ⬝ᵥ shellProjection G e X
  simp [GaussianNorm.normSq,dotProduct,sq]

theorem shell_compare {k : ℕ} [NeZero k] (hk : chiWidth≤√(k:ℝ)) {Q G : Matrix ι ι ℝ} (hQ : Q.PosDef) (hG : G.PosDef)
    (e : ι→ℝ) {R : ℝ} (hR : 0≤R) {P : Set (Fin (k+1)→ι→ℝ)} (hP : MeasurableSet P) (K : ℝ)
    (hcap : ∀X∈P, let d:=(k:ℝ)+1
        let z:=GaussianNorm.normSq (shellProjection G e X)
        let t:=R*√z/d
        0<z ∧ -K≤log axisMass+d*Angular.envelope 1 t-t*(5+chiWidth)/2+centralLog d Q G (scatter X)-R^2*Gram.loss G⁻¹ e/2)
    (f : (Fin (k+1)→ι→ℝ)→ℝ≥0∞) (hf : Measurable f) {δ : ℝ≥0∞}
    (htest : ∀u : Fin (k+1)→ℝ,GaussianNorm.normSq u=R^2 → (∫⁻X,f X ∂observed G (rankMeans u e))≤δ) :
    (∫⁻X in P,f X ∂rows (Fin (k+1)) Q)≤SingleLower.ee K*δ := by
  let μ:=GaussianNorm.law (0:Fin (k+1)→ℝ)
  let ν:=rows (Fin (k+1)) Q
  let d:=(k:ℝ)+1
  let Z (X : Fin (k+1)→ι→ℝ):=GaussianNorm.normSq (shellProjection G e X)
  let I (X : Fin (k+1)→ι→ℝ):=∫⁻z,SingleLower.ee (R*(shellProjection G e X ⬝ᵥ z)/√(GaussianNorm.normSq z)) ∂μ
  let A (X : Fin (k+1)→ι→ℝ):=centralLog d Q G (scatter X)-R^2*Gram.loss G⁻¹ e/2
  have high := averaged_shell hQ hG e R f hf htest
  simp only [Nat.cast_add,Nat.cast_one] at high
  change (∫⁻X,I X*SingleLower.ee (A X)*f X ∂ν)≤δ at high
  have weight (X : Fin (k+1)→ι→ℝ) (hx : X∈P) : SingleLower.ee (-K)≤I X*SingleLower.ee (A X):=by
    obtain ⟨hz,hval⟩:=hcap X hx
    let t:=R*√(Z X)/d
    let loss:=d*Angular.envelope 1 t-t*(5+chiWidth)/2
    have hlog : -K≤log axisMass+loss+A X:=by dsimp only [loss,A,t,d,Z];linarith only [hval]
    have low := spherical_integral hk (shellProjection G e X) hz hR
    change ENNReal.ofReal (axisMass*exp loss)≤I X at low
    calc
      _≤SingleLower.ee (log axisMass+loss+A X):=ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hlog)
      _=ENNReal.ofReal (axisMass*exp loss)*SingleLower.ee (A X):=by rw [SingleLower.ee_add];unfold SingleLower.ee;rw [exp_add,exp_log axisMass_pos]
      _≤_:=mul_le_mul' low le_rfl
  have out : SingleLower.ee (-K)*(∫⁻X in P,f X ∂ν)≤δ:=by
    rw [←lintegral_const_mul _ hf]
    apply le_trans (setLIntegral_mono' hP (fun X h=>mul_le_mul' (weight X h) (le_rfl (a:=f X)))) ((setLIntegral_le_lintegral ..).trans high)
  have he : SingleLower.ee K*SingleLower.ee (-K)=1:=by rw [←SingleLower.ee_add,add_neg_cancel,SingleLower.ee_zero]
  have result:=mul_le_mul' (le_rfl (a:=SingleLower.ee K)) out
  rwa [←mul_assoc,he,one_mul] at result

end
end ConfidenceBalls.Contact
