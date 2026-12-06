module

public import ConfidenceBalls.ContactWindowBoxes
public import ConfidenceBalls.ContactWindowLowerFaces
public import ConfidenceBalls.ContactWindowLowerTilt
public import ConfidenceBalls.ContactWindowDesign

/-! The exact likelihood ratio for the inflated competing model on a
moving support plane, with the whole dimension and bias scale included. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

theorem competing_conormal {G : DiagnosticMatrix} (hG : G.PosDef) {v : ℝ} (hv : 0<v) (i j : Fin 2) (hij : i≠j) :
    competingMatrix v G i j=(-tiltRatio v G i j) • nominalMatrix v G i j := by
  obtain ⟨c,hc,_,score,hr,_⟩:=design_certificate hG hv i j hij
  let H:=point v G i j
  let A:=nominalMatrix v G i j
  let e:=registry j
  have he : e≠0:=by intro he;have h:=congrFun he j;simp [e,registry] at h
  have hH : H.PosDef:=(point_spec hG hv i j hij).1
  let b:=freeLength v G H e
  let k:=freeRoot v G H e
  obtain ⟨hk,hb,hE,_,_⟩:=freeRoot_spec hv hG hH he
  have eqk : rankRoot v b G H e=k:=by
    obtain ⟨hu,hU⟩:=positiveRoot_spec hv hb (Gram.loss_nonneg hH.posSemidef (G⁻¹*ᵥe))
    let l:=rankRoot v b G H e
    change 0<l at hu
    change l^2=v*l+b*signal G H e at hU
    change k^2=v*k+b*signal G H e at hE
    have Hk : v≤k:=le_max_left ..
    have hl : (l-k)*(l+k-v)=0:=by linear_combination hU-hE
    exact sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_right (by linarith only [hu,Hk]))
  change normalAt v b k G H e= -tiltRatio v G i j • A
  rw [←hr,←eqk]
  symm
  apply rank_normal_unique (0:Fin 2) hG hH hv hb e ((nominal_symmetric hG hv i j hij).smul _)
  intro X hx
  have h1:= (free_affine_support (0:Fin 2) hv hG hH he).1
  change _=rankRate (Fin 2) v G e b H at h1
  have h2:=c.competing_eq
  rw [hc] at h2
  have hh:=c.competing_support X hx
  rw [score X hx,score _ c.point_mem,hc] at hh
  have hupper : freeRate (Fin 2) v G e X≤rankRate (Fin 2) v G e b X:=by
    apply csInf_le (s:={z:ℝ|∃t≥0,orbitAccept (Fin 2) G v z X (spike t e)}) ⟨0,fun _ ⟨_,_,u⟩=>accepted_nonneg hv hG u⟩
    exact ⟨b,hb,(rank_accept (0:Fin 2) hG hx hv hb e).mpr le_rfl⟩
  rw [←h1,h2,Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  change 1+(-c.ratio*(A*X).trace- -c.ratio*(A*H).trace)≤_
  change 1-c.ratio*((A*X).trace-(A*H).trace)≤_ at hh
  linarith only [hh,hupper]

def windowPrior (v r : ℝ) (D : DiagnosticMatrix) (i j : Fin 2) :=
  priorVariance (v/r) D (point (v/r) D i j) (registry j)

theorem window_competing_rate {D : DiagnosticMatrix} (hD : D.PosDef) {v r : ℝ} (hv : 0<v) (hr : 0<r)
    (i j : Fin 2) (hij : i≠j) :
    let T:=windowCov v r D i j
    let F:=D+spike (windowPrior v r D i j) (registry j)
    T.PosDef ∧ F.PosDef ∧ v • T=windowGram v r D i j ∧
      wishartCost v F (v • T)=r ∧ dualNormal F T⁻¹= -tiltRatio (v/r) D i j • nominalMatrix (v/r) D i j := by
  let s:=v/r
  let H:=point s D i j
  let e:=registry j
  let q:=priorVariance s D H e
  let F:=D+spike q e
  let T:=windowCov v r D i j
  have hs : 0<s:=div_pos hv hr
  have hh:=(point_spec hD hs i j hij)
  have hH : H.PosDef:=hh.1
  have hT : T=s⁻¹ • H:=by change v⁻¹ • (r • H)=s⁻¹ • H;rw [smul_smul];congr 1;dsimp [s];field_simp
  have hp : T.PosDef:=hT ▸ hH.smul (inv_pos.mpr hs)
  have he : e≠0:=by intro he;have hl:=congrFun he j;simp [e,registry] at hl
  have hq : 0≤q:=div_nonneg (le_max_left ..) hs.le
  have hF : F.PosDef:=hD.add_posSemidef (spike_psd hq _)
  have ht : s • T=H:=by rw [hT,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  have hvg : v • T=windowGram v r D i j:=by change v • (v⁻¹ • _)=_;rw [smul_smul,mul_inv_cancel₀ hv.ne',one_smul]
  have ha:=(paper_contact_geometry hD hs i j hij).2.2.1 H hH hh.2.2.1 hh.2.2.2
  have hcost : wishartCost s F H=1 := (free_gaussian_cost (0:Fin 2) hs hD hH he).symm.trans ha.2
  rw [←ht,cost_scale hp hs] at hcost
  have hi : T⁻¹=s • H⁻¹:=by
    rw [hT];apply Matrix.inv_eq_right_inv
    simp [smul_smul,hs.ne',mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne')]
  refine ⟨hp,hF,hvg,?_,?_⟩
  · rw [cost_scale hp hv];change v*divergence F T=r
    change v/r*divergence F T=1 at hcost
    field_simp at hcost;linarith
  · rw [←competing_conormal hD hs i j hij]
    change dualNormal F T⁻¹=competingMatrix s D i j
    rw [hi]
    exact (free_gaussian_parameters hs hD hH he).2.1.symm

end
end ConfidenceBalls.Contact
