module

public import ConfidenceBalls.ContactGaussianDesign
public import ConfidenceBalls.ContactWindowDensity

/-! Continuity of the actual testing normals and tilted Gaussian
covariances as the dimension-to-exponent ratio changes. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

def nominalTilt (v : ℝ) (G : DiagnosticMatrix) (i j : Fin 2):=tiltedCov G (nominalMatrix v G i j) 1
def competingTilt (v : ℝ) (G : DiagnosticMatrix) (i j : Fin 2):=tiltedCov G (nominalMatrix v G i j) (-(tiltRatio v G i j))

theorem nominal_symmetric {G : DiagnosticMatrix} (hG : G.PosDef) {v : ℝ} (hv : 0<v) (i j : Fin 2) (hij : i≠j) :
    (nominalMatrix v G i j).IsSymm := by
  let H:=point v G i j
  let b:=squaredContact v G i j
  have hh : H.PosDef:=(point_spec hG hv i j hij).1
  have hb : 0≤b:=(paper_contact_geometry hG hv i j hij).1.le
  exact dualNormal_symm hG (dual_precision_pos hv hb (positiveRoot_spec hv hb (Gram.loss_nonneg hh.posSemidef _)).1 hh _)

theorem tilted_domain {G : DiagnosticMatrix} (hG : G.PosDef) {v : ℝ} (hv : 0<v) (i j : Fin 2) (hij : i≠j) :
    nominalMatrix v G i j≠0 ∧ 0<tiltRatio v G i j ∧ (nominalTilt v G i j).PosDef ∧ (competingTilt v G i j).PosDef := by
  obtain ⟨c,_,_,he,hr,_⟩:=design_certificate hG hv i j hij
  obtain ⟨hn,ht,hu⟩:=contact_domain c (0:Fin 2) hv hG (nominal_symmetric hG hv i j hij) he
  rw [hr] at hu
  exact ⟨hn,hr ▸ c.ratio_pos,ht.inv,hu.inv⟩

private theorem varying_normal {G H : DiagnosticMatrix} (hH : H.PosDef) (e : Fin 2→ℝ) {v b k : ℝ} (hk : k≠0)
    {α : Type*} {l : Filter α} {V B K : α→ℝ} {D : α→DiagnosticMatrix} (hV : Tendsto V l (𝓝 v))
    (hB : Tendsto B l (𝓝 b)) (hK : Tendsto K l (𝓝 k)) (hD : Tendsto D l (𝓝 H)) :
    Tendsto (fun n=>normalAt (V n) (B n) (K n) G (D n) e) l (𝓝 (normalAt v b k G H e)) := by
  have hi:=(continuousAt_matrix_inv H (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hH.det_pos.ne')).tendsto.comp hD
  unfold normalAt dualNormal dualPrecision
  exact (tendsto_const_nhds (x:=(1/2:ℝ))).smul (tendsto_const_nhds.sub
    ((hV.smul hi).add ((hB.div hK hk).smul tendsto_const_nhds)))

theorem normals_continuous {G : DiagnosticMatrix} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ) (i j : Fin 2) (hij : i≠j) :
    ContinuousAt (fun v=>nominalMatrix v G i j) τ ∧ ContinuousAt (fun v=>competingMatrix v G i j) τ := by
  let H v:=point v G i j
  let B v:=squaredContact v G i j
  have hC:=point_continuous hG hτ i j hij
  have hB:=contact_continuous hG hτ i j hij
  have hP : (H τ).PosDef:=(point_spec hG hτ i j hij).1
  have hb : 0≤B τ:=(paper_contact_geometry hG hτ i j hij).1.le
  have signal_cont (e : Fin 2→ℝ) : ContinuousAt (fun v=>signal G (H v) e) τ:=(continuous_signal G e).continuousAt.comp hC
  have kcont : ContinuousAt (fun v=>rankRoot v (B v) G (H v) (registry i)) τ:=by
    unfold rankRoot positiveRoot
    have :=signal_cont (registry i)
    fun_prop (disch:=assumption)
  have kfree : ContinuousAt (fun v=>freeRoot v G (H v) (registry j)) τ :=
    continuousAt_id.max ((signal_cont _).div_const _)
  have bfree : ContinuousAt (fun v=>freeLength v G (H v) (registry j)) τ:=
    continuousAt_const.max (((signal_cont _).sub (continuousAt_id.mul_const _)).div_const _)
  refine ⟨varying_normal hP _ (positiveRoot_spec hτ hb (Gram.loss_nonneg hP.posSemidef _)).1.ne' tendsto_id hB.tendsto kcont.tendsto hC.tendsto,
    varying_normal hP _ (hτ.trans_le (le_max_left ..)).ne' tendsto_id bfree.tendsto kfree.tendsto hC.tendsto⟩

theorem tilts_continuous {G : DiagnosticMatrix} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ) (i j : Fin 2) (hij : i≠j) :
    ContinuousAt (fun v=>tiltRatio v G i j) τ ∧ ContinuousAt (fun v=>nominalTilt v G i j) τ ∧
      ContinuousAt (fun v=>competingTilt v G i j) τ := by
  obtain ⟨ca,cb⟩:=normals_continuous hG hτ i j hij
  let A:=nominalMatrix τ G i j
  have ha:=nominal_symmetric hG hτ i j hij
  obtain ⟨hne,_,ht,hv⟩:=tilted_domain hG hτ i j hij
  have he : (A*A).trace≠0:=by
    have hh:=scoreEnergy_pos (G:=(1:DiagnosticMatrix)) Matrix.PosDef.one ha hne
    simpa only [scoreEnergy,Matrix.mul_one] using hh.ne'
  have tr : ContinuousAt (fun v=>tiltRatio v G i j) τ:=
    (continuous_id.matrix_trace.continuousAt.comp (cb.mul ca)).neg.div
      (continuous_id.matrix_trace.continuousAt.comp (ca.mul ca)) he
  have invc {s : ℝ→ℝ} (hs : ContinuousAt s τ) (hp : (tiltedCov G A (s τ)).PosDef) :
      ContinuousAt (fun v=>tiltedCov G (nominalMatrix v G i j) (s v)) τ:=by
    let P v:=G⁻¹-(2*s v)•nominalMatrix v G i j
    have hc : ContinuousAt P τ:=continuousAt_const.sub ((continuousAt_const.mul hs).smul ca)
    have hP : (P τ).det≠0:=by
      have hh:=hp.det_pos.ne'
      change ((P τ)⁻¹).det≠0 at hh
      rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv'] at hh
      intro he';rw [he',_root_.inv_zero] at hh;exact hh rfl
    exact (continuousAt_matrix_inv (P τ) (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hP)).comp hc
  exact ⟨tr,invc continuousAt_const ht,invc tr.neg hv⟩

end
end ConfidenceBalls.Contact
