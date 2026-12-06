module

public import ConfidenceBalls.ContactWindowPriorOpt
public import ConfidenceBalls.ContactGaussianDesign
public import ConfidenceBalls.GaussianLabelRegimes

/-! At the point of contact the actual face with its length unprescribed
has slack. This permits perturbing every admissible full Gram on that
face to strict feasibility at the same diagnostic. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MultiGaussian MultiFace TraceGaussian
open scoped Matrix Topology

noncomputable section

theorem nominal_free_strict {G : DiagnosticMatrix} (hG : G.PosDef) {v : ℝ} (hv : 0<v) (i j : Fin 2) (hij : i≠j) :
    freeRate (Fin 2) v G (registry i) (point v G i j)<1 := by
  let H:=point v G i j
  let B:=squaredContact v G i j
  let e:=registry i
  let f:=registry j
  let A:=nominalMatrix v G i j
  have hp:=(point_spec hG hv i j hij).1
  have hb:=(paper_contact_geometry hG hv i j hij).1.le
  have hi : e≠0:=by intro he;have hh:=congrFun he i;simp [e,registry] at hh
  have rankBound (X : DiagnosticMatrix) (hx : X.PosDef) :
      freeRate (Fin 2) v G e X≤rankRate (Fin 2) v G e B X := by
    apply csInf_le (s:={z:ℝ | ∃b≥0,orbitAccept (Fin 2) G v z X (spike b e)}) ⟨0,fun _ ⟨_,_,u⟩=>accepted_nonneg hv hG u⟩
    exact ⟨B,hb,(rank_accept (0:Fin 2) hG hx hv hb e).mpr le_rfl⟩
  obtain ⟨c,hc,hB,hsc,_,_⟩:=design_certificate hG hv i j hij
  have hn:=c.nominal_eq
  change rankRate (Fin 2) v G e c.bias c.point=1 at hn
  rw [hB,hc] at hn
  by_contra! h
  have heq : freeRate (Fin 2) v G e H=1:=le_antisymm ((rankBound H hp).trans hn.le) h
  let a:=freeLength v G H e
  let k:=freeRoot v G H e
  let W:=normalAt v a k G H e
  have hfree:= (free_affine_support (0:Fin 2) hv hG hp hi).2
  change ∀X,X.PosDef→freeRate (Fin 2) v G e H+((W*X).trace-(W*H).trace)≤freeRate (Fin 2) v G e X at hfree
  have hws : W.IsSymm:=dualNormal_symm hG (dual_precision_pos hv (le_max_left ..) ((freeRoot_spec hv hG hp hi).1) hp _)
  have heW : W=A:=rank_normal_unique (0:Fin 2) hG hp hv hb e hws (fun X hx=>by rw [hn,←heq];exact (hfree X hx).trans (rankBound X hx))
  let T:=v • G
  have hT : T.PosDef:=hG.smul hv
  have low (x : Fin 2→ℝ) : freeRate (Fin 2) v G x T≤0:=by
    simpa only [divergence_self hG,mul_zero] using (central_trial (0:Fin 2) hv hG hG x).2
  have ht:=(hfree T hT).trans (low e)
  rw [heq,heW] at ht
  have hh:=c.competing_support T hT
  rw [hsc T hT,hsc _ c.point_mem,hc] at hh
  change 1-c.ratio*((A*T).trace-(A*H).trace)≤freeRate (Fin 2) v G f T at hh
  have hzero:=(hh.trans (low f))
  nlinarith only [ht,hzero,c.ratio_pos]

theorem strict_own_slice {G : Full (Fin 2)} (hG : G.PosDef) {v : ℝ} (hv : 0<v) (i j : Fin 2) (hij : i≠j) :
    ∃ z<1, ∃S,jointAccept (incl (freeFace i)) G v z S ∧ MultiFace.diag S=point v (MultiFace.diag G) i j := by
  have hD : (MultiFace.diag G).PosDef:=hG.submatrix (Option.some_injective (Fin 2))
  have h:=nominal_free_strict hD hv i j hij
  refine ⟨_,h,(slice_projection hG hv i (point_spec hD hv i j hij).1).mpr le_rfl⟩

end
end ConfidenceBalls.Contact
