module

public import ConfidenceBalls.ContactMonotoneData

/-! Interpretation of the signed node certificates for every common
pair of feasible Grams and every vertex of a weight cell. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set
open scoped Matrix Topology

noncomputable section

def edgeShift (a : Fin 6) (H : M2) : ℝ := (perturbSign a:ℝ)*(nodePerturb:ℝ)/(den:ℝ)*boxCoord a H
def edgeLimit (a : Fin 6) : ℝ := (perturbSign a:ℝ)*(nodePerturb:ℝ)/(den:ℝ)*(coarseEdge a:ℝ)/100

private theorem node_extra (j : Fin 33) (a : Fin 6) (H : M2) :
    extra (nodeRow j a true) H-extra (nodeRow j a false) H=edgeShift a H := by
  fin_cases a <;> norm_num [nodeRow,extra,perturbSign,nodePerturb,boxCoord,den,edgeShift] <;> ring

private theorem coded_lower (k : Fin 3) (i : ℕ) :
    (lowerCode k i:ℝ)/10^12=lowerQuadratic k (nodeFraction i) := by
  unfold lowerCode lowerQuadratic nodeFraction;push_cast;ring

private theorem node_upper {S V : M3} (hs : closedFace true S) (hv : closedFace false V)
    (same : diagnostic S=diagnostic V) (j : Fin 33) (a : Fin 6) :
    pairValue S V (nodeFraction j)+edgeShift a (diagnostic S)≤
      cap j (nodeRow j a true) true (nodeNumerator j)+cap j (nodeRow j a false) false (nodeNumerator j) := by
  let r f := nodeRow j a f
  let H := diagnostic S
  let q := nodeFraction j
  have tr := commonTraceBounds hs hv same
  have hd := (closedFacePositive hs).submatrix (Fin.succ_injective 2)
  have hc (f : Bool) := checked_nodes j a f
  have h1 := faceBound true S hs tr.1 (hc true)
  have h2 := faceBound false V hv tr.2 (hc false)
  rw [scoreIdentity _ (closedFacePositive hs).isHermitian.isSymm (hc true)] at h1
  rw [scoreIdentity _ (closedFacePositive hv).isHermitian.isSymm (hc false),←same] at h2
  have hf : fraction j true (nodeNumerator j)=q := by unfold fraction q nodeFraction nodeNumerator fractionCode;simp;ring
  have hg : fraction j false (nodeNumerator j)=1-q := by linarith only [hf,fractionSum j (nodeNumerator j)]
  have hw : centerWeight (r false)=centerWeight (r true) := by simp only [r,centerWeight,nodeRow,Bool.false_eq_true,↓reduceIte]
  change _*Fiber.loss H (anchor S) (centerWeight (r true)) + (if true then (1:ℝ) else -1)*extra (r true) H≤_ at h1
  change _*Fiber.loss H (anchor V) (centerWeight (r false)) + (if false then (1:ℝ) else -1)*extra (r false) H≤_ at h2
  simp [hw,hf,hg] at h1 h2
  have h := Fiber.lower hd (q • anchor S+(1-q) • anchor V) (centerWeight (r true))
  rw [Fiber.loss_affine _ _ _ _ (by ring : q+(1-q)=1)] at h
  change pairValue S V q≤q*Fiber.loss H (anchor S) (centerWeight (r true))+(1-q)*Fiber.loss H (anchor V) (centerWeight (r true)) at h
  have he : extra (r true) H-extra (r false) H=edgeShift a H := node_extra j a H
  change pairValue S V q+edgeShift a H≤_
  linarith only [h1,h2,h,he]

private theorem code_margin (i : Fin 32) (right : Bool) (a : Fin 6) :
    let j := endIndex i right
    cap j (nodeRow j a true) true (nodeNumerator j)+cap j (nodeRow j a false) false (nodeNumerator j)+19/40000≤
      lowerQuadratic (primalIndex i) (nodeFraction j)+edgeLimit a := by
  let j := endIndex i right
  have hh (f : Bool) := singleCap (checked_nodes j a f)
  have hc : ((singleCapCode (nodeRow j a true) true:ℝ)+singleCapCode (nodeRow j a false) false)-
      lowerCode (primalIndex i) j*2000000000+19*50000000000000000≤
      (perturbSign a:ℝ)*coarseEdge a*400000000000000000 := by exact_mod_cast node_margins i right a
  have ha := hh true
  have hb := hh false
  have hl := coded_lower (primalIndex i) j
  change _+_+19/40000 ≤lowerQuadratic (primalIndex i) (nodeFraction j)+edgeLimit a
  change cap j (nodeRow j a true) true (nodeNumerator j)+cap j (nodeRow j a false) false (nodeNumerator j)+19/40000 ≤_
  norm_num [den,logDen,nodePerturb,edgeLimit] at ha hb ⊢
  linarith only [ha,hb,hc,hl]

theorem node_bound {S V : M3} (hs : closedFace true S) (hv : closedFace false V)
    (same : diagnostic S=diagnostic V) (i : Fin 32) (right : Bool) (a : Fin 6) :
    let j:=endIndex i right
    pairValue S V (nodeFraction j)+edgeShift a (diagnostic S)+19/40000≤lowerQuadratic (primalIndex i) (nodeFraction j)+edgeLimit a := by
  exact (add_le_add (node_upper hs hv same (endIndex i right) a) le_rfl).trans (code_margin i right a)

end
end ConfidenceBalls.Contact.Peak.Upper
