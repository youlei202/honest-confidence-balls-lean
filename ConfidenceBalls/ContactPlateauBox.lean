module

public import ConfidenceBalls.ContactPlateauData
public import ConfidenceBalls.ContactPeakUpper

/-! Every feasible common Gaussian diagnostic with mixture loss above
the certified lower bound lies in the same three-coordinate box. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set
open scoped Matrix

noncomputable section

def boxCoord (a : Fin 6) (H : M2) : ℝ :=
  if a.val/2=0 then H 0 0 else if a.val/2=1 then H 0 1 else H 1 1

def PeakBox (H : M2) : Prop :=
  H 0 0∈Icc (2933814/1000000 : ℝ) (2958333/1000000) ∧
  H 0 1∈Icc (-924374/1000000 : ℝ) (-901094/1000000) ∧
  H 1 1∈Icc (3303556/1000000 : ℝ) (3334844/1000000)

private theorem other (i : Fin 400) (hi : i≠retained) :
    cap i rows[i.val]! true+cap i rows[i.val]! false+19/640000≤certifiedLevel := by
  have H := capTotalCode (checkedRows i)
  have hc : (capCode rows[i.val]!:ℝ)*640000+19*(den:ℝ)*2*logDen ≤ 2153172433*2*(logDen:ℝ)*640000 := by
    exact_mod_cast allOtherCells i hi
  norm_num [den,logDen,certifiedLevel] at hc H ⊢
  linarith

theorem retained_above {S V : M3} (hs : closedFace true S) (hv : closedFace false V)
    (same : diagnostic S=diagnostic V) {p : ℝ} (hp : p∈Icc (0:ℝ) 1)
    (hval : certifiedLevel<Fiber.value (diagnostic S) (p • anchor S+(1-p) • anchor V)) :
    certifiedLevel-19/640000<Fiber.value (diagnostic S) (fraction retained true • anchor S+fraction retained false • anchor V) := by
  by_contra! h
  apply hval.not_ge (continuousGrid hs hv same hp (by norm_num [certifiedLevel]) _)
  intro i
  by_cases hi : i=retained
  · subst i;linarith
  · have tr := commonTraceBounds hs hv same
    exact (add_le_add (midpointUpper hs hv same tr.1 tr.2 i) (le_rfl : 19/640000≤(19/640000:ℝ))).trans (other i hi)

theorem singleCap {i : ℕ} {r : Row} {f : Bool} {numerator : Option ℤ} (hr : FaceValid i r f numerator) :
    cap i r f numerator≤(singleCapCode r f:ℝ)/(2*(den:ℝ)*logDen) := by
  have hl : 0≤lam r f := div_nonneg (by exact_mod_cast hr.1.le) (by norm_num [den])
  have H := mul_le_mul_of_nonneg_left (negLog_le hr) hl
  dsimp only [cap]
  unfold lam eps at *
  norm_num [singleCapCode,den,logDen] at H ⊢
  linarith

private theorem signedExtra (a : Fin 6) (H : M2) :
    extra (perturbedRow a true) H-extra (perturbedRow a false) H=
      (perturbSign a:ℝ)*(perturbation:ℝ)/(den:ℝ)*boxCoord a H := by
  fin_cases a <;> norm_num [perturbedRow,perturbedRows,extra,perturbSign,perturbation,boxCoord,den] <;> ring

private theorem twoCaps (a : Fin 6) :
    cap retained (perturbedRow a true) true+cap retained (perturbedRow a false) false+19/640000-certifiedLevel≤
      (perturbSign a:ℝ)*(perturbation:ℝ)/(den:ℝ)*(intervalEdge a:ℝ)/1000000 := by
  have hh (f : Bool) := singleCap (perturbationValid a f)
  have hc : (((singleCapCode (perturbedRow a true) true:ℝ)+singleCapCode (perturbedRow a false) false)*640000+
       19*(den:ℝ)*2*logDen-2153172433*2*logDen*640000)*1000000≤
       (perturbSign a:ℝ)*perturbation*intervalEdge a*2*logDen*640000 := by exact_mod_cast perturbationCaps a
  have ha := hh true
  have hb := hh false
  norm_num [den,logDen,certifiedLevel] at ha hb hc ⊢
  linarith

theorem diagnostic_box {S V : M3} (hs : closedFace true S) (hv : closedFace false V)
    (same : diagnostic S=diagnostic V) {p : ℝ} (hp : p∈Icc (0:ℝ) 1)
    (hval : certifiedLevel<Fiber.value (diagnostic S) (p • anchor S+(1-p) • anchor V)) : PeakBox (diagnostic S) := by
  let H := diagnostic S
  let val := Fiber.value H (fraction retained true • anchor S+fraction retained false • anchor V)
  have hl : certifiedLevel-19/640000<val := retained_above hs hv same hp hval
  have tr := commonTraceBounds hs hv same
  have hd := (closedFacePositive hs).submatrix (Fin.succ_injective 2)
  have hs' := (closedFacePositive hs).isHermitian.isSymm
  have hv' := (closedFacePositive hv).isHermitian.isSymm
  have edge (a : Fin 6) :
      (perturbSign a:ℝ)*(perturbation:ℝ)/(den:ℝ)*boxCoord a H≤(perturbSign a:ℝ)*(perturbation:ℝ)/(den:ℝ)*(intervalEdge a:ℝ)/1000000 := by
    let r f := perturbedRow a f
    have hc (f : Bool) := perturbationValid a f
    have h1 := faceBound true S hs tr.1 (hc true)
    have h2 := faceBound false V hv tr.2 (hc false)
    rw [scoreIdentity _ hs' (hc true)] at h1
    rw [scoreIdentity _ hv' (hc false),←same] at h2
    have hw : centerWeight (r false)=centerWeight (r true) := rfl
    change fraction retained true*Fiber.loss H (anchor S) (centerWeight (r true)) + (if true then (1:ℝ) else -1)*extra (r true) H≤_ at h1
    change fraction retained false*Fiber.loss H (anchor V) (centerWeight (r false)) + (if false then (1:ℝ) else -1)*extra (r false) H≤_ at h2
    simp [hw] at h1 h2
    have h := Fiber.lower hd (fraction retained true • anchor S + fraction retained false • anchor V) (centerWeight (r true))
    rw [Fiber.loss_affine _ _ _ _ (fractionSum _)] at h
    change val≤fraction retained true*Fiber.loss H (anchor S) (centerWeight (r true))+fraction retained false*Fiber.loss H (anchor V) (centerWeight (r true)) at h
    have hh : extra (r true) H-extra (r false) H=_ := signedExtra a H
    linarith only [h1,h2,h,hl,hh,twoCaps a]
  have h0 := edge 0
  have h1 := edge 1
  have h2 := edge 2
  have h3 := edge 3
  have h4 := edge 4
  have h5 := edge 5
  norm_num [boxCoord,intervalEdge,perturbSign,perturbation,den] at h0 h1 h2 h3 h4 h5
  change PeakBox H
  unfold PeakBox
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

end
end ConfidenceBalls.Contact.Peak.Upper
