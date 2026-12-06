module

public import ConfidenceBalls.ContactGaussianGeometry

/-! Global comparison in the dimension-to-confidence ratio. Reducing the
diagnostic Gram and its noncentrality by the same fraction before adding the
central covariance transfers the two sublevels at once. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

def dimensionTransfer (v τ p : ℝ) (G H : Matrix ι ι ℝ) := p • H+(τ-p*v) • G

theorem dimension_rank_transfer (a : η) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {v τ p b : ℝ} (hv : 0<v) (hτ : 0<τ) (hp : 0<p) (hvt : p*v≤τ) (hb : 0≤b) (e : ι→ℝ) :
    let Z:=dimensionTransfer v τ p G H
    rankRate η τ G e (p*b) Z≤p*rankRate η v G e b H ∧ freeRate η τ G e Z≤p*rankRate η v G e b H := by
  obtain ⟨T,q,hT,hh,hc⟩:=rank_realized a hG hH hv hb e
  let S:=p • (v • T)+(τ-p*v) • G
  have hS : S.PosDef:=((hT.smul hv).smul hp).add_posSemidef (hG.posSemidef.smul (sub_nonneg.mpr hvt))
  let Z:=dimensionTransfer v τ p G H
  have eqn : Z=spike (p*b) q+S := by
    change p • H+(τ-p*v) • G=_
    rw [hh,tiltedDiagnostic,spike,smul_add,smul_smul,add_assoc];rfl
  have hpB:=mul_nonneg hp.le hb
  let z:=wishartCost τ G S+(p*b)*Gram.loss G⁻¹ (q-e)/2
  have ha : orbitAccept η G τ z Z (spike (p*b) e) := by
    refine ⟨S,factorAt a (p*b) q,factorAt a (p*b) e,hS,?_,factorAt_gram a hpB e,?_⟩
    · rw [factorAt_gram a hpB q,eqn]
    · rw [factorAt_diff a hpB]
  have hry:=cost_transfer hG (hT.smul hv) hv hτ hp hvt
  rw [cost_scale hT hv] at hry
  have hrate : z≤p*rankRate η v G e b H := by
    change wishartCost τ G S+_≤_
    change wishartCost τ G S≤_ at hry
    rw [← hc];nlinarith only [hry]
  change rankRate η τ G e (p*b) Z≤_ ∧ freeRate η τ G e Z≤_
  refine ⟨le_trans ?_ hrate,le_trans ?_ hrate⟩
  · exact csInf_le ⟨0,fun _ hg=>accepted_nonneg hτ hG hg⟩ ha
  · exact csInf_le ⟨0,fun _ ⟨_,_,hg⟩=>accepted_nonneg hτ hG hg⟩ ⟨p*b,hpB,ha⟩

theorem dimension_common_transfer (a : η) {G : Matrix ι ι ℝ} (hG : G.PosDef)
    {e f : ι→ℝ} (hf : f≠0) {v τ p : ℝ} (hv : 0<v) (hτ : 0<τ) (hp : 0<p)
    (hp1 : p≤1) (hvt : p*v≤τ) {z : Matrix ι ι ℝ × ℝ} (hz : z∈commonDiagnostics η v G e f) :
    (dimensionTransfer v τ p G z.1,p*z.2)∈commonDiagnostics η τ G e f := by
  obtain ⟨hH,hb,hE,hF⟩:=hz
  have hh:=(dimension_rank_transfer a hG hH hv hτ hp hvt hb e).1
  let b:=freeLength v G z.1 f
  have hc:=(dimension_rank_transfer a hG hH hv hτ hp hvt (show 0≤b from le_max_left ..) f).2
  have hw:= (free_affine_support a hv hG hH hf).1
  change freeRate η v G f z.1=rankRate η v G f b z.1 at hw
  rw [← hw] at hc
  change rankRate η v G e z.2 z.1≤1 at hE
  exact ⟨(hH.smul hp).add_posSemidef (hG.posSemidef.smul (sub_nonneg.mpr hvt)),mul_nonneg hp.le hb,
    hh.trans ((mul_le_mul_of_nonneg_left hE hp.le).trans (by simpa using hp1)),
    hc.trans ((mul_le_mul_of_nonneg_left hF hp.le).trans (by simpa using hp1))⟩

theorem scaled_contact_le {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) {v τ p : ℝ}
    (hv : 0<v) (hτ : 0<τ) (hp : 0<p) (hp1 : p≤1) (hvt : p*v≤τ) (i j : Fin 2) (hij : i≠j) :
    p*squaredContact v G i j≤squaredContact τ G i j := by
  obtain ⟨c,hc,hb⟩:=registryContact hG hv i j hij
  have hn : registry j≠0 := by intro hf;have hh:=congrFun hf j;simp [registry] at hh
  have hx:=dimension_common_transfer (0 : Fin 2) hG hn hv hτ hp hp1 hvt hc
  have he:=(paper_contact_geometry hG hτ i j hij).2.2.2 (p*c.bias) (mul_nonneg hp.le c.bias_pos.le)
  rw [← hb]
  exact he.2.mp ⟨_,hx.1,hx.2.2.1,hx.2.2.2⟩

/-- The contact is nondecreasing and its ratio to the dimension parameter
is nonincreasing. These two global estimates imply local Lipschitz
continuity at every positive dimension parameter. -/
theorem contact_dimension_bounds {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef)
    {v τ : ℝ} (hv : 0<v) (hvt : v≤τ) (i j : Fin 2) (hij : i≠j) :
    squaredContact v G i j≤squaredContact τ G i j ∧
    squaredContact τ G i j≤(τ/v)*squaredContact v G i j := by
  have hτ:=hv.trans_le hvt
  refine ⟨by simpa using scaled_contact_le hG hv hτ zero_lt_one le_rfl (by simpa using hvt) i j hij,?_⟩
  have he:=scaled_contact_le hG hτ hv (div_pos hv hτ) ((div_le_one hτ).mpr hvt)
    (by rw [div_mul_cancel₀ _ hτ.ne']) i j hij
  field_simp [hv.ne',hτ.ne'] at he ⊢
  linarith

theorem contact_dimension_lipschitz {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) {τ : ℝ}
    (hτ : 0<τ) (i j : Fin 2) (hij : i≠j) (v : ℝ) (hv : 0<v) :
    |squaredContact v G i j-squaredContact τ G i j|≤
      (squaredContact τ G i j/τ)*|v-τ| := by
  rcases le_total v τ with hh | hh
  · obtain ⟨h1,h2⟩:=contact_dimension_bounds hG hv hh i j hij
    rw [abs_of_nonpos (sub_nonpos.mpr h1),abs_of_nonpos (sub_nonpos.mpr hh)]
    field_simp [hτ.ne',hv.ne'] at h2 ⊢
    linarith
  · obtain ⟨h1,h2⟩:=contact_dimension_bounds hG hτ hh i j hij
    rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (sub_nonneg.mpr hh)]
    field_simp [hτ.ne'] at h2 ⊢
    linarith

theorem contact_continuous {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) {τ : ℝ}
    (hτ : 0<τ) (i j : Fin 2) (hij : i≠j) : ContinuousAt (fun v=>squaredContact v G i j) τ := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K:=squaredContact τ G i j/τ
  have hK : 0<K:=div_pos (paper_contact_geometry hG hτ i j hij).1 hτ
  filter_upwards [Metric.ball_mem_nhds τ (div_pos hε hK),lt_mem_nhds hτ] with v hv hp
  have h:=contact_dimension_lipschitz hG hτ i j hij v hp
  rw [Metric.mem_ball,Real.dist_eq] at hv
  rw [Real.dist_eq]
  exact h.trans_lt (by change K*|v-τ|<ε;nlinarith only [(lt_div_iff₀ hK).mp hv])

end
end ConfidenceBalls.Contact
