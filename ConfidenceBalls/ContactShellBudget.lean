module

public import ConfidenceBalls.ContactShellCompare
public import ConfidenceBalls.ContactWindowNominal

/-! Accounting for the exact dimension, sample Gram and bias length in
the spherical change of measure on a thin diagnostic box. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

def shellPenalty (m : ℝ):=|log axisMass|+m*(5+chiWidth)/2+m+m^3

theorem signal_bound (G : DiagnosticMatrix) (e : Fin 2→ℝ) (Y : DiagnosticMatrix) {h : ℝ} (hh : ∀i j, |Y i j|≤h) :
    |signal G Y e|≤(∑i,|(G⁻¹*ᵥe) i|)^2*h := by
  let p:=G⁻¹*ᵥe
  have he : signal G Y e=∑i,∑j,p i*Y i j*p j:=by
    change (∑i,p i*(∑j,Y i j*p j))=_
    simp only [Finset.mul_sum,mul_assoc]
  rw [he]
  calc
    _≤∑i,∑j,|p i*Y i j*p j|:=(Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs ..)
    _≤∑i,∑j,|p i| * h * |p j|:=Finset.sum_le_sum (fun i _=>Finset.sum_le_sum fun j _=>by rw [abs_mul,abs_mul];gcongr;exact hh i j)
    _=_:=by simp only [Fin.sum_univ_two,p];ring

theorem shell_budget {k : ℕ} [NeZero k] (hk : chiWidth≤√(k:ℝ)) {v L b r m : ℝ} (hL : 0<L) (hv : 0<v) (hb : 0≤b) (hm : 0≤m)
    (hd : (k:ℝ)+1=L*v) {G H : DiagnosticMatrix} (hG : G.PosDef) (hH : H.PosDef) (e : Fin 2→ℝ)
    (hr : rankRate (Fin 2) v G e b H=r) (hz : 0<signal G H e)
    (hcoeff : b/(2*rankRoot v b G H e*signal G H e)≤m) (P : Set (Fin (k+1)→Fin 2→ℝ)) (hP : MeasurableSet P)
    (hbox : ∀X∈P, let T:=scaledGram L X
      let z:=signal G T e
      0<z ∧ √(b*z)/v≤m ∧ |(normalAt v b (rankRoot v b G H e) G H e*(T-H)).trace|≤m/L ∧
        |z-signal G H e|≤m/√L)
    (f : (Fin (k+1)→Fin 2→ℝ)→ℝ≥0∞) (hf : Measurable f) {δ : ℝ≥0∞}
    (htest : ∀u : Fin (k+1)→ℝ,GaussianNorm.normSq u=L*b → (∫⁻X,f X ∂observed G (rankMeans u e))≤δ) :
    (∫⁻X in P,f X ∂rows (Fin (k+1)) (v⁻¹•H))≤SingleLower.ee (r*L+shellPenalty m)*δ := by
  let Q:=v⁻¹•H
  let R:=√(L*b)
  have hR : R^2=L*b:=sq_sqrt (mul_nonneg hL.le hb)
  refine shell_compare hk (hH.smul (inv_pos.mpr hv)) hG e (R:=R) (sqrt_nonneg _) hP (r*L+shellPenalty m) ?_ f hf (fun u hu=>htest u (hu.trans hR))
  intro X hx
  let T:=scaledGram L X
  let z:=signal G T e
  let A:=normalAt v b (rankRoot v b G H e) G H e
  let c:=b/(2*rankRoot v b G H e*signal G H e)
  obtain ⟨hp,ht,hn,hs⟩:=hbox X hx
  change 0<z at hp
  change |(A*(T-H)).trace|≤m/L at hn
  have es : L • T=scatter X:=by simp [T,scaledGram,smul_smul,hL.ne']
  have en : GaussianNorm.normSq (shellProjection G e X)=L*z:=by rw [scatter_signal,←es,signal_smul]
  have er : R*√(L*z)/((k:ℝ)+1)=√(b*z)/v:=by
    rw [hd];dsimp only [R];rw [sqrt_mul hL.le,sqrt_mul hL.le,sqrt_mul hb,show √L*√b*(√L*√z)=(√L)^2 * (√b*√z) by ring,sq_sqrt hL.le];field_simp
  have ec : centralLog ((k:ℝ)+1) Q G (scatter X)=L*centralLog v Q G T:=by
    rw [hd,←es];simp only [centralLog,Matrix.mul_smul,trace_smul,smul_eq_mul];ring
  dsimp only
  rw [en,er,ec,hR]
  refine ⟨mul_pos hL hp,?_⟩
  have cc:=shell_log_lower (0:Fin 2) hv hb hG hH e hz hp.le
  rw [hr] at cc
  change (-r)-(A*(T-H)).trace-c*(z-signal G H e)^2≤centralLog v Q G T-b*Gram.loss G⁻¹ e/2+sphericalGain v b z at cc
  have bound:=mul_le_mul_of_nonneg_left cc hL.le
  have err₁:= (le_div_iff₀ hL).mp ((le_abs_self _).trans hn)
  have hc : 0≤c:=div_nonneg hb (mul_nonneg (by exact mul_nonneg (by norm_num) (positiveRoot_spec hv hb hz.le).1.le) hz.le)
  have ee₂:= (sq_le_sq₀ (abs_nonneg _) (div_nonneg hm (sqrt_nonneg _))).mpr hs
  rw [sq_abs,div_pow,sq_sqrt hL.le] at ee₂
  have err₂:= (le_div_iff₀ hL).mp ee₂
  have err₃:=mul_le_mul hcoeff err₂ (mul_nonneg (sq_nonneg _) hL.le) hm
  have err₄:=mul_le_mul_of_nonneg_right ht (show 0≤(5+chiWidth)/2 by linarith only [chiWidth_pos])
  change -(r*L+shellPenalty m)≤log axisMass+((k:ℝ)+1)*Angular.envelope 1 (√(b*z)/v)-
      (√(b*z)/v)*(5+chiWidth)/2+L*centralLog v Q G T-L*b*Gram.loss G⁻¹ e/2
  rw [hd];unfold shellPenalty
  unfold sphericalGain at bound
  change c*((z-signal G H e)^2*L)≤m*m^2 at err₃
  nlinarith only [bound,err₁,err₃,err₄,neg_abs_le (log axisMass)]

end
end ConfidenceBalls.Contact
