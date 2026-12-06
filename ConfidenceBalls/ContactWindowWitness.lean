module

public import ConfidenceBalls.ContactShellBudget
public import ConfidenceBalls.ContactThinSequence

/-! The common Gaussian reference, observable box and nominal
domination in the logarithmic moving window, along the actual
dimension and bias sequence. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

private theorem actual_shell_budget {d : ℕ} (hdeg : thinDegrees d) {v L b r m : ℝ} (hL : 0<L) (hv : 0<v) (hb : 0≤b) (hm : 0≤m)
    (hd : (d:ℝ)=L*v) {G H : DiagnosticMatrix} (hG : G.PosDef) (hH : H.PosDef) (e : Fin 2→ℝ)
    (hr : rankRate (Fin 2) v G e b H=r) (hz : 0<signal G H e) (hcoeff : b/(2*rankRoot v b G H e*signal G H e)≤m)
    (P : Set (Fin d→Fin 2→ℝ)) (hP : MeasurableSet P)
    (hbox : ∀X∈P, let T:=scaledGram L X
      let z:=signal G T e
      0<z ∧ √(b*z)/v≤m ∧ |(normalAt v b (rankRoot v b G H e) G H e*(T-H)).trace|≤m/L ∧ |z-signal G H e|≤m/√L)
    (f : (Fin d→Fin 2→ℝ)→ℝ≥0∞) (hf : Measurable f) {δ : ℝ≥0∞}
    (htest : ∀u : Fin d→ℝ,GaussianNorm.normSq u=L*b → (∫⁻X,f X ∂observed G (rankMeans u e))≤δ) :
    (∫⁻X in P,f X ∂rows (Fin d) (v⁻¹•H))≤SingleLower.ee (r*L+shellPenalty m)*δ := by
  obtain ⟨k,rfl,hk,hs⟩:=hdeg
  let _ : NeZero k:=⟨by omega⟩
  have hw : chiWidth≤√(k:ℝ):=by dsimp only [thinWidth] at hs;linarith only [chiWidth_pos,hs]
  exact shell_budget hw hL hv hb hm (by simpa only [Nat.cast_succ] using hd) hG hH e hr hz hcoeff P hP hbox f hf htest

theorem actual_window_boxes (d : ℕ→ℕ) (L b : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {D : DiagnosticMatrix} (hD : D.PosDef)
    (i j : Fin 2) (hij : i≠j) (hb : Tendsto b atTop (𝓝 (squaredContact τ D i j))) (hn : ∀ᶠ n in atTop,0≤b n) :
    WindowBoxes d L b D i j := by
  let B:=squaredContact τ D i j
  let v n:=(d n:ℝ)/L n
  let r n:=testingExponent (v n) D i j (b n)
  let s n:=v n/r n
  let H n:=windowGram (v n) (r n) D i j
  let Q n:=windowCov (v n) (r n) D i j
  let A n:=nominalMatrix (s n) D i j
  let T:=point τ D i j
  let e:=registry i
  let z n:=signal D (H n) e
  let Z:=signal D T e
  let k n:=rankRoot (v n) (b n) D (H n) e
  let K:=rankRoot τ B D T e
  have hpB : 0<B:=(paper_contact_geometry hD hτ i j hij).1
  have hpT : T.PosDef:=(point_spec hD hτ i j hij).1
  have he : e≠0:=by intro he;have hh:=congrFun he i;simp [e,registry] at hh
  have hZ : 0<Z:=Gram.loss_pos hpT (fun h=>he (by have hh:=Gram.solve hD e;rw [h,mulVec_zero] at hh;exact hh.symm))
  have hK : 0<K:=(positiveRoot_spec hτ hpB.le hZ.le).1
  have cr : Tendsto r atTop (𝓝 1):=testing_tendsto_one hτ hD i j hij hv hb hn
  have cs : Tendsto s atTop (𝓝 τ):=by simpa only [s,v,Pi.div_def,div_one] using hv.div cr one_ne_zero
  have cH : Tendsto H atTop (𝓝 T):=by simpa only [H,windowGram,T,s,Function.comp_def,one_smul] using cr.smul ((point_continuous hD hτ i j hij).tendsto.comp cs)
  have cQ : Tendsto Q atTop (𝓝 (τ⁻¹•T)):= (hv.inv₀ hτ.ne').smul cH
  have cA : Tendsto A atTop (𝓝 (nominalMatrix τ D i j)):= (normals_continuous hD hτ i j hij).1.tendsto.comp cs
  have cz : Tendsto z atTop (𝓝 Z):=(continuous_signal D e).continuousAt.tendsto.comp cH
  have ck : Tendsto k atTop (𝓝 K):=by
    unfold k K rankRoot positiveRoot
    apply Filter.Tendsto.div_const
    exact hv.add (continuous_sqrt.continuousAt.tendsto.comp ((hv.pow 2).add (((tendsto_const_nhds (x:=(4:ℝ))).mul hb).mul cz)))
  let coef n:=b n/(2*k n*z n)
  let Co:=B/(2*K*Z)
  have cc : Tendsto coef atTop (𝓝 Co):=hb.div (((ck.const_mul 2).mul cz)) (by positivity)
  have dom : ∀ᶠ n in atTop,(Q n).PosDef ∧ (A n).IsSymm ∧ A n≠0:=by
    filter_upwards [hv.eventually (lt_mem_nhds hτ),cr.eventually (lt_mem_nhds zero_lt_one),cs.eventually (lt_mem_nhds hτ)] with n a h t
    exact ⟨((point_spec hD t i j hij).1.smul h).smul (inv_pos.mpr a),nominal_symmetric hD t i j hij,(tilted_domain hD t i j hij).1⟩
  obtain ⟨C,hC,boxes⟩:=uniform_thin_boxes d L hτ hL hv cQ cA dom
  let F:=(∑a,|(D⁻¹*ᵥe) a|)^2*C
  let U:=√((B+1)*(Z+2))/(τ/2)
  let m:=max 1 (max C (max F (max U (Co+1))))
  have mpos : 1≤m:=le_max_left ..
  have mC : C≤m:=(le_max_left ..).trans (le_max_right ..)
  have mF : F≤m:=(le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have mU : U≤m:=(le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have mCo : Co+1≤m:=(le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  let C':=max C (shellPenalty m)
  let P n:=unscaledBox (d n) (Q n) (A n)
  have C'1 : 1≤C':=hC.trans (le_max_left ..)
  have van : Tendsto (fun n=>F/√(L n)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hL)
  have dim:=SingleLower.dimension_tendsto d L hτ hL hv
  refine ⟨C',P,C'1,?_⟩
  filter_upwards [boxes,hn,hL.eventually_gt_atTop 0,hv.eventually (lt_mem_nhds (half_lt_self hτ)),
    cr.eventually (lt_mem_nhds zero_lt_one),eventually_thinDegrees d dim,
    cz.eventually (lt_mem_nhds (half_lt_self hZ)),cz.eventually (gt_mem_nhds (show Z<Z+1 by linarith)),
    hb.eventually (gt_mem_nhds (show B<B+1 by linarith)),cc.eventually (gt_mem_nhds (show Co<Co+1 by linarith)),
    van.eventually (gt_mem_nhds (lt_min (by positivity : 0<Z/4) zero_lt_one))] with n hh hbn hl vh rr hdeg zn ztop bn cn dn
  have vn : 0<v n:=(half_pos hτ).trans vh
  obtain ⟨hH,hz,rate,norm⟩:=window_nominal_rate hD vn hbn i j hij rr
  have hg : v n•Q n=H n:=by change v n • ((v n)⁻¹ • H n)=H n;rw [smul_smul,mul_inv_cancel₀ vn.ne',one_smul]
  have small (X : Fin (d n)→Fin 2→ℝ) (hx : X∈P n) :
      |(A n*(scaledGram (L n) X-H n)).trace|≤C/L n ∧ ∀a c,|(scaledGram (L n) X-H n) a c|≤C/√(L n):=by
    have hu:=hh.2 X hx;change _≤_ ∧ ∀a c,|(_-v n•Q n) a c|≤_ at hu; rwa [hg] at hu
  have hlo:=hh.1
  refine ⟨measurable_unscaledBox ..,(inv_anti₀ (mul_pos (zero_lt_one.trans_le hC) (sqrt_pos.mpr hl)) (mul_le_mul_of_nonneg_right (le_max_left ..) (sqrt_nonneg _))).trans hlo,?_,?_⟩
  · intro X hx
    exact ⟨(small X hx).1.trans (div_le_div_of_nonneg_right (le_max_left ..) hl.le),
      fun a c=>((small X hx).2 a c).trans (div_le_div_of_nonneg_right (le_max_left ..) (sqrt_nonneg _))⟩
  · intro f mf _ δ hw
    have cap:=actual_shell_budget hdeg hl vn hbn (zero_le_one.trans mpos)
      (show (d n:ℝ)=L n*v n by dsimp only [v];field_simp) hD hH e rate hz (show coef n≤m from cn.le.trans mCo)
      (P n) (measurable_unscaledBox ..) (f:=f)
    have hbound (X : Fin (d n)→Fin 2→ℝ) (hx : X∈P n) :
        let W:=scaledGram (L n) X
        let y:=signal D W e
        0<y ∧ √(b n*y)/v n≤m ∧ |(normalAt (v n) (b n) (k n) D (H n) e*(W-H n)).trace|≤m/L n ∧ |y-z n|≤m/√(L n):=by
      let W:=scaledGram (L n) X
      let y:=signal D W e
      have g:=signal_bound D e (W-H n) ((small X hx).2)
      rw [←signal_sub] at g
      have hdel : |y-z n|≤F/√(L n):=g.trans_eq (by dsimp only [F];ring)
      have hd' := hdel.trans dn.le
      have lo:= (abs_le.mp (hd'.trans (min_le_left ..))).1
      have hi:= (abs_le.mp (hd'.trans (min_le_right ..))).2
      have ypos : 0<y:=by linarith only [lo,zn,hZ]
      have yup : y≤Z+2:=by linarith only [hi,ztop]
      have hy : √(b n*y)/v n≤U:=div_le_div₀ (sqrt_nonneg _) (sqrt_le_sqrt (mul_le_mul bn.le yup ypos.le (by positivity))) (half_pos hτ) vh.le
      refine ⟨ypos,hy.trans mU,?_,hdel.trans (div_le_div_of_nonneg_right mF (sqrt_nonneg _))⟩
      change |(normalAt (v n) (b n) (k n) D (H n) e*(W-H n)).trace|≤m/L n
      rw [norm];exact (small X hx).1.trans (div_le_div_of_nonneg_right mC hl.le)
    exact (cap hbound mf hw).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (add_le_add_right (le_max_right ..) _))) le_rfl)

end
end ConfidenceBalls.Contact
