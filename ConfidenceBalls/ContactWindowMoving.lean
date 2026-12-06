module

public import ConfidenceBalls.ContactJumpContinuity
public import ConfidenceBalls.ContactWindowTest

/-! Uniform tangency tests for simultaneous perturbations of the study
covariance and of the dimension-to-exponent ratio. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {α : Type*} {l : Filter α} {v : α→ℝ} {D : α→DiagnosticMatrix} {τ : ℝ} {G : DiagnosticMatrix}

private theorem inverse_tendsto {t : α→DiagnosticMatrix} {T : DiagnosticMatrix} (hT : T.PosDef) (ht : Tendsto t l (𝓝 T)) :
    Tendsto (fun n=>(t n)⁻¹) l (𝓝 T⁻¹) :=
  (continuousAt_matrix_inv T (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hT.det_pos.ne')).tendsto.comp ht

private theorem loss_cont : Continuous (fun z : DiagnosticMatrix×(Fin 2→ℝ)=>Gram.loss z.1 z.2):=by
  unfold Gram.loss Matrix.mulVec dotProduct;fun_prop

private theorem core_normal (e : Fin 2→ℝ) {v₀ b k : ℝ} {D₀ H₀ : DiagnosticMatrix} (hD : D₀.PosDef) (hH : H₀.PosDef) (hk : k≠0) :
    ContinuousAt (fun z : ℝ×ℝ×ℝ×DiagnosticMatrix×DiagnosticMatrix=>normalAt z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 e) (v₀,b,k,D₀,H₀) := by
  let x:=(v₀,b,k,D₀,H₀)
  have gi:=inverse_tendsto hD (continuous_snd.snd.snd.fst.continuousAt (x:=x)).tendsto
  have hi:=inverse_tendsto hH (continuous_snd.snd.snd.snd.continuousAt (x:=x)).tendsto
  have pc:=(show Continuous (fun S : DiagnosticMatrix=>S*ᵥe) by fun_prop).continuousAt.tendsto.comp gi
  have ac:=(show Continuous (fun s : Fin 2→ℝ=>vecMulVec s s) by unfold vecMulVec;fun_prop).continuousAt.tendsto.comp pc
  unfold normalAt dualNormal dualPrecision
  exact (tendsto_const_nhds (x:=(1/2:ℝ))).smul (gi.sub (((continuous_fst.continuousAt (x:=x)).smul hi).add
    (((continuous_snd.fst.continuousAt (x:=x)).div (continuous_snd.snd.fst.continuousAt (x:=x)) hk).smul ac)))

private theorem root_limits {H : α→DiagnosticMatrix} {H₀ : DiagnosticMatrix} {B : α→ℝ} {B₀ : ℝ}
    (hG : G.PosDef) (e f : Fin 2→ℝ) (hf : f≠0) (vs : Tendsto v l (𝓝 τ)) (Gs : Tendsto D l (𝓝 G))
    (hH : Tendsto H l (𝓝 H₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun n=>rankRoot (v n) (B n) (D n) (H n) e) l (𝓝 (rankRoot τ B₀ G H₀ e)) ∧
    Tendsto (fun n=>freeRoot (v n) (D n) (H n) f) l (𝓝 (freeRoot τ G H₀ f)) := by
  have gi:=inverse_tendsto hG Gs
  have pcont (u : Fin 2→ℝ) : Tendsto (fun n=>(D n)⁻¹*ᵥu) l (𝓝 (G⁻¹*ᵥu)):=
    (show Continuous (fun X : DiagnosticMatrix=>X*ᵥu) by fun_prop).continuousAt.tendsto.comp gi
  have sc (u : Fin 2→ℝ) : Tendsto (fun n=>signal (D n) (H n) u) l (𝓝 (signal G H₀ u)):=
    loss_cont.continuousAt.tendsto.comp (hH.prodMk_nhds (pcont u))
  have gc : Tendsto (fun n=>Gram.loss (D n)⁻¹ f) l (𝓝 (Gram.loss G⁻¹ f)):=
    loss_cont.continuousAt.tendsto.comp (gi.prodMk_nhds (tendsto_const_nhds (x:=f)))
  constructor
  · unfold rankRoot positiveRoot
    exact (vs.add ((vs.pow 2).add (((tendsto_const_nhds (x:=(4:ℝ))).mul hB).mul (sc e))).sqrt).div_const 2
  · exact vs.max ((sc f).div gc (Gram.loss_pos hG.inv hf).ne')

private theorem limits_normal_at {H : α→DiagnosticMatrix} {H₀ : DiagnosticMatrix} {B K : α→ℝ} {B₀ k : ℝ}
    (e : Fin 2→ℝ) (hG : G.PosDef) (hH : H₀.PosDef) (hk : k≠0) (vs : Tendsto v l (𝓝 τ)) (bs : Tendsto B l (𝓝 B₀))
    (ks : Tendsto K l (𝓝 k)) (Gs : Tendsto D l (𝓝 G)) (Hs : Tendsto H l (𝓝 H₀)) :
    Tendsto (fun n=>normalAt (v n) (B n) (K n) (D n) (H n) e) l (𝓝 (normalAt τ B₀ k G H₀ e)) := by
  have gi:=inverse_tendsto hG Gs
  have hi:=inverse_tendsto hH Hs
  have pc := (show Continuous (fun S : DiagnosticMatrix=>S*ᵥe) by fun_prop).continuousAt.tendsto.comp gi
  have ac := (show Continuous (fun s : Fin 2→ℝ=>vecMulVec s s) by unfold vecMulVec;fun_prop).continuousAt.tendsto.comp pc
  unfold normalAt dualNormal dualPrecision
  exact (tendsto_const_nhds (x:=(1/2:ℝ))).smul (gi.sub ((vs.smul hi).add ((bs.div ks hk).smul ac)))

theorem moving_normals (hG : G.PosDef) (hτ : 0<τ) (i j : Fin 2) (hij : i≠j)
    (vs : Tendsto v l (𝓝 τ)) (Gs : Tendsto D l (𝓝 G)) (hDs : ∀ᶠ n in l,(D n).PosDef) :
    Tendsto (fun n=>nominalMatrix (v n) (D n) i j) l (𝓝 (nominalMatrix τ G i j)) ∧
    Tendsto (fun n=>competingMatrix (v n) (D n) i j) l (𝓝 (competingMatrix τ G i j)) := by
  have hh:=design_contact_tendsto hτ hG i j hij vs Gs (vs.eventually (lt_mem_nhds hτ)) hDs
  let H n:=point (v n) (D n) i j
  let H₀:=point τ G i j
  let B n:=squaredContact (v n) (D n) i j
  let B₀:=squaredContact τ G i j
  have hH : Tendsto H l (𝓝 H₀):=continuous_fst.continuousAt.tendsto.comp hh
  have hB : Tendsto B l (𝓝 B₀):=continuous_snd.continuousAt.tendsto.comp hh
  have pH : H₀.PosDef:=(point_spec hG hτ i j hij).1
  have pB : 0≤B₀:=(paper_contact_geometry hG hτ i j hij).1.le
  have he : registry j≠0:=by intro he;have h:=congrFun he j;simp [registry] at h
  obtain ⟨rk,rj⟩:=root_limits hG (registry i) (registry j) he vs Gs hH hB
  have lb:=(freeLength_continuous hG he).tendsto.comp (vs.prodMk_nhds (Gs.prodMk_nhds hH))
  constructor
  · have kn : rankRoot τ B₀ G H₀ (registry i)≠0:=(positiveRoot_spec hτ pB (Gram.loss_nonneg pH.posSemidef (G⁻¹*ᵥregistry i))).1.ne'
    unfold nominalMatrix
    exact limits_normal_at (registry i) hG pH kn vs hB rk Gs hH
  · have kn : freeRoot τ G H₀ (registry j)≠0:=(hτ.trans_le (le_max_left ..)).ne'
    unfold competingMatrix
    exact limits_normal_at (registry j) hG pH kn vs lb rj Gs hH

theorem moving_tilts (hG : G.PosDef) (hτ : 0<τ) (i j : Fin 2) (hij : i≠j)
    (vs : Tendsto v l (𝓝 τ)) (Gs : Tendsto D l (𝓝 G)) (hDs : ∀ᶠ n in l,(D n).PosDef) :
    Tendsto (fun n=>tiltRatio (v n) (D n) i j) l (𝓝 (tiltRatio τ G i j)) ∧
    Tendsto (fun n=>nominalTilt (v n) (D n) i j) l (𝓝 (nominalTilt τ G i j)) ∧
    Tendsto (fun n=>competingTilt (v n) (D n) i j) l (𝓝 (competingTilt τ G i j)) := by
  obtain ⟨ca,cb⟩:=moving_normals hG hτ i j hij vs Gs hDs
  let A:=nominalMatrix τ G i j
  have ha:=nominal_symmetric hG hτ i j hij
  obtain ⟨hne,_,ht,hv⟩:=tilted_domain hG hτ i j hij
  have e0 : (A*A).trace≠0:=by
    have hs:=scoreEnergy_pos (G:=(1:DiagnosticMatrix)) Matrix.PosDef.one ha hne
    simpa only [scoreEnergy,Matrix.mul_one] using hs.ne'
  have tracec : Continuous (fun X : DiagnosticMatrix=>X.trace):=by fun_prop
  have tr : Tendsto (fun n=>tiltRatio (v n) (D n) i j) l (𝓝 (tiltRatio τ G i j)):=
    (tracec.continuousAt.tendsto.comp (cb.mul ca)).neg.div (tracec.continuousAt.tendsto.comp (ca.mul ca)) e0
  have invc {s : ℝ} {S : α→ℝ} (hs : Tendsto S l (𝓝 s)) (hp : (tiltedCov G A s).PosDef) :
      Tendsto (fun n=>tiltedCov (D n) (nominalMatrix (v n) (D n) i j) (S n)) l (𝓝 (tiltedCov G A s)):=by
    let P:=G⁻¹-(2*s) • A
    have hx : P.det≠0:=by
      have hh:=hp.det_pos.ne';change (P⁻¹).det≠0 at hh
      rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv'] at hh
      intro he';rw [he',_root_.inv_zero] at hh;exact hh rfl
    exact (continuousAt_matrix_inv P (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hx)).tendsto.comp
      ((inverse_tendsto hG Gs).sub ((tendsto_const_nhds.mul hs).smul ca))
  exact ⟨tr,invc tendsto_const_nhds ht,invc tr.neg hv⟩

theorem moving_contact_tails (hG : G.PosDef) (hτ : 0<τ) (i j : Fin 2) (hij : i≠j)
    (vs : Tendsto v l (𝓝 τ)) (Gs : Tendsto D l (𝓝 G)) (hDs : ∀ᶠ n in l,(D n).PosDef) :
    ∃C>0, ∀ᶠ n in l, ∀L>0, ∀d:ℕ, (d:ℝ)=v n*L → (τ/8)*L≤((d:ℝ)-2-2)/2 →
    (∀u:Fin d→ℝ, L*squaredContact (v n) (D n) i j≤GaussianNorm.normSq u →
      (scoreLaw (D n) (nominalMatrix (v n) (D n) i j) (rankMeans u (registry i))).real (Ioi (L*cutHeight (v n) (D n) i j))≤C/√L*exp (-L)) ∧
    (∀u:Fin d→ℝ,(scoreLaw (D n) (nominalMatrix (v n) (D n) i j) (rankMeans u (registry j))).real (Iic (L*cutHeight (v n) (D n) i j))≤C/√L*exp (-L)) := by
  have hp:=tilted_domain hG hτ i j hij
  obtain ⟨htr,ht,hv⟩:=moving_tilts hG hτ i j hij vs Gs hDs
  have ca:=(moving_normals hG hτ i j hij vs Gs hDs).1
  have hpos:=vs.eventually (lt_mem_nhds hτ)
  have hs : ∀ᶠ n in l,(nominalMatrix (v n) (D n) i j).IsSymm:=(hDs.and hpos).mono (fun n h=>nominal_symmetric h.1 h.2 i j hij)
  have hc : 0<τ/8:=by positivity
  obtain ⟨K,hK,hs₁⟩:=locally_uniform_score hp.2.2.1 (nominal_symmetric hG hτ i j hij) hp.1 ht ca
    ((hDs.and hpos).mono (fun n h=>(tilted_domain h.1 h.2 i j hij).2.2.1)) hs hc
  obtain ⟨J,hJ,hs₂⟩:=locally_uniform_score hp.2.2.2 (nominal_symmetric hG hτ i j hij) hp.1 hv ca
    ((hDs.and hpos).mono (fun n h=>(tilted_domain h.1 h.2 i j hij).2.2.2)) hs hc
  let t:=tiltRatio τ G i j/2
  have ht' : 0<t:=half_pos hp.2.1
  refine ⟨max K (J/t),hK.trans_le (le_max_left ..),?_⟩
  filter_upwards [hDs,hpos,hs₁,hs₂,htr.eventually (le_mem_nhds (half_lt_self hp.2.1))] with n hn hp' h₁ h₂ hr
  intro L hL d hd hcut
  obtain ⟨hA,hB⟩:=exact_contact_tails hL hp' hd hn i j hij hK hJ (h₁ d L hL hcut) (h₂ d L hL hcut)
  constructor
  · intro u hu;apply (hA u hu).trans;gcongr;exact le_max_left ..
  · intro u;apply (hB u).trans
    have hr' : J/tiltRatio (v n) (D n) i j≤J/t:=div_le_div_of_nonneg_left hJ.le ht' hr
    gcongr;exact hr'.trans (le_max_right ..)

end
end ConfidenceBalls.Contact
