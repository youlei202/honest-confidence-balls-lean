module

public import ConfidenceBalls.Angular
public import ConfidenceBalls.ContactPeak
public import Mathlib.Tactic

/-! Exact two-dimensional directional supports for the diagnostic contact.
A rank-one contraction of the central Wishart cost and the scalar angular
profiling theorem imply the full noncentral supporting inequality. -/

@[expose] public section

noncomputable section

namespace ConfidenceBalls.Contact.Diagnostic

open Matrix Real Set
open scoped Matrix

/-- All symmetric two-by-two real matrices, stored in the coordinates (11,12,22). -/
structure Sym where
  a : ℝ
  b : ℝ
  d : ℝ

def Sym.mat (m : Sym) : Peak.M2 := !![m.a,m.b;m.b,m.d]
def Sym.det (m : Sym) : ℝ := m.a*m.d-m.b^2
def Sym.Pos (m : Sym) : Prop := 0<m.a ∧ 0<m.det
def Sym.adj (m : Sym) : Sym := ⟨m.d,-m.b,m.a⟩
def pairing (m n : Sym) : ℝ := m.a*n.a+2*m.b*n.b+m.d*n.d
def form (m : Sym) (x y : ℝ) : ℝ := m.a*x^2+2*m.b*x*y+m.d*y^2
def invForm (m : Sym) (x y : ℝ) : ℝ := form m.adj x y / m.det

def covariance : Sym := ⟨41/40,39/40,6/5⟩
def precision : Sym := ⟨640/149,-520/149,1640/447⟩
def colX (second : Bool) : ℝ := if second then precision.b else precision.a
def colY (second : Bool) : ℝ := if second then precision.d else precision.b
def colDiag (second : Bool) : ℝ := if second then precision.d else precision.a
def coord (second : Bool) : Fin 2 := if second then 1 else 0
def z (H : Sym) (f : Bool) : ℝ := form H (colX f) (colY f)
def slope (W : Sym) (f : Bool) : ℝ := (colDiag f-invForm W (colX f) (colY f))/2
def central (H : Sym) : ℝ := (pairing precision H-2-log (H.det/covariance.det))/2

/-- `f=true` is the second difference column, hence registry one is nominally reliable. -/
def nominal (H : Sym) (f : Bool) (B : ℝ) : ℝ := Angular.nominal (central H) 1 (colDiag f) (z H f) B
/-- `f` here indexes the free difference on the competing face. -/
def competing (H : Sym) (f : Bool) : ℝ := central H - Angular.positiveCost 1 (z H f/colDiag f)

theorem formPositive {m : Sym} (h : m.Pos) {x y : ℝ} (hu : x ≠ 0 ∨ y ≠ 0) : 0 < form m x y := by
  have he : m.a*form m x y = (m.a*x+m.b*y)^2+m.det*y^2 := by unfold form Sym.det; ring
  by_contra! hle
  have bad := mul_nonpos_of_nonneg_of_nonpos h.1.le hle
  rw [he] at bad
  by_cases hy : y=0
  · have hx : x≠0 := hu.resolve_right (not_not.mpr hy)
    simp [hy] at bad
    exact bad.elim h.1.ne' hx
  · linarith [sq_nonneg (m.a*x+m.b*y),mul_pos h.2 (sq_pos_of_ne_zero hy)]

private theorem adjPos {m : Sym} (h : m.Pos) : m.adj.Pos := by
  have hd : 0<m.d := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos h.1.le hn
    have hd := h.2
    unfold Sym.det at hd
    nlinarith [sq_nonneg m.b]
  exact ⟨hd,by simpa [Sym.det,Sym.adj,mul_comm] using h.2⟩

private theorem columnNonzero (f : Bool) : colX f ≠ 0 ∨ colY f ≠ 0 := by
  cases f <;> left <;> norm_num [colX,precision]

private theorem columnPos (f : Bool) : 0 < colDiag f := by cases f <;> norm_num [colDiag,precision]

theorem matrixCoversAll {M : Peak.M2} (h : M.PosDef) : ∃ H : Sym, H.Pos ∧ H.mat=M := by
  let H : Sym := ⟨M 0 0,M 0 1,M 1 1⟩
  have hs : M 1 0 = M 0 1 := congrFun (congrFun h.isHermitian.isSymm 0) 1
  have hm : H.mat=M := by ext i j; fin_cases i <;> fin_cases j <;> simp [H,Sym.mat,hs]
  refine ⟨H,⟨?_,?_⟩,hm⟩
  · simpa [H] using h.diag_pos (i:=0)
  · simpa [H,Sym.det,Matrix.det_fin_two,hs,pow_two] using h.det_pos

private theorem energyRayleigh {H W : Sym} (hw : W.Pos) {x y : ℝ}
    (hu : x≠0 ∨ y≠0) :
    let q := form H x y/invForm W x y
    q^2+W.det*H.det ≤ pairing W H*q := by
  let m := form W.adj x y
  let z := form H x y
  let k := H.a*x*(W.b*x-W.a*y)+H.b*(x*(W.d*x-W.b*y)+y*(W.b*x-W.a*y))+H.d*y*(W.d*x-W.b*y)
  have hm : 0 < m := formPositive (adjPos hw) hu
  have he : pairing W H*m*z-W.det*z^2-m^2*H.det=k^2 := by
    dsimp [m,z,k,form,Sym.adj,pairing,Sym.det]
    ring
  change (z/(m/W.det))^2+W.det*H.det ≤ pairing W H*(z/(m/W.det))
  rw [div_div_eq_mul_div]
  field_simp [hm.ne']
  nlinarith only [mul_nonneg hw.2.le (sq_nonneg k),
    congrArg (fun r : ℝ ↦ W.det*r) he]

private theorem projectedCentral {tr det q : ℝ} (hd : 0<det) (hq : 0<q)
    (ht : q^2+det ≤ tr*q) :
    Angular.positiveCost 1 q ≤ (tr-2-log det)/2 := by
  have he : det/q ≤ tr-q := (div_le_iff₀ hq).2 (by nlinarith)
  have hl := log_le_sub_one_of_pos (div_pos hd hq)
  rw [log_div hd.ne' hq.ne'] at hl
  have bound : q-1-log q ≤ tr-2-log det := by linarith
  by_cases hy : 1<q
  · simp [Angular.positiveCost,hy]; linarith
  · simp [Angular.positiveCost,hy]; linarith [log_le_sub_one_of_pos hq]

/-- A noncentral cost is bounded below by the Chernoff supporting plane with
arbitrary positive precision `W`. This inequality is global in `H` and `B`. -/
theorem directionalSupport {H W : Sym} (hh : H.Pos) (hw : W.Pos) (f : Bool) {B : ℝ} (hb : 0≤B) :
    (pairing precision H-pairing W H)/2+log (covariance.det*W.det)/2+B*slope W f ≤ nominal H f B := by
  let h := invForm W (colX f) (colY f)
  let q := z H f/h
  let s := (pairing W H-2-log (W.det*H.det))/2
  have u := columnNonzero f
  have hp : 0<h := div_pos (formPositive (adjPos hw) u) hw.2
  have hz : 0<z H f := formPositive hh u
  have hproj : Angular.positiveCost 1 q ≤ s :=
    projectedCentral (mul_pos hw.2 hh.2) (div_pos hz hp) (energyRayleigh hw u)
  have hmin := (Angular.profiled s zero_lt_one hp hz.le).2.2
    (mem_image_of_mem (Angular.nominal s 1 h (z H f)) (show B ∈ Ici (0:ℝ) from hb))
  change s-Angular.positiveCost 1 q ≤ Angular.nominal s 1 h (z H f) B at hmin
  have base : 0 < covariance.det := by norm_num [covariance,Sym.det]
  change _ ≤ (pairing precision H-2-log (H.det/covariance.det))/2+B*colDiag f/2-
    Angular.envelope 1 (√(B*z H f))
  unfold Angular.nominal at hmin
  unfold s at hmin hproj
  rw [log_mul hw.2.ne' hh.2.ne'] at hmin hproj
  rw [log_mul base.ne' hw.2.ne',log_div hh.2.ne' base.ne']
  change _+_+B*((colDiag f-h)/2) ≤ _
  linarith

/-- The competing cost is the actual minimum over all nonnegative squared
lengths. A nonnegative directional slope removes that unbounded nuisance. -/
theorem competingSupport {H W : Sym} (hh : H.Pos) (hw : W.Pos) (f : Bool) (hs : 0≤slope W f) :
    (pairing precision H-pairing W H)/2+log (covariance.det*W.det)/2 ≤ competing H f := by
  let b := max (z H f-1*colDiag f) 0/(colDiag f)^2
  have hb : 0≤b := div_nonneg (le_max_right _ _) (sq_nonneg _)
  have eqn : nominal H f b = competing H f :=
    (Angular.profiled (central H) zero_lt_one (columnPos f) (formPositive hh (columnNonzero f)).le).1
  have h := directionalSupport hh hw f hb
  rw [eqn] at h
  linarith [mul_nonneg hb hs]

/-- Feasible squared lengths and their contact in the magnitude coordinate. -/
def feasible (f : Bool) : Set ℝ :=
  {B | 0 ≤ B ∧ ∃ H : Sym, H.Pos ∧ nominal H f B ≤ 1 ∧ competing H (!f) ≤ 1}
def contact (f : Bool) : ℝ := √(sSup (feasible f))

theorem envelopeAgrees (x : ℝ) : Angular.envelope 1 x = Peak.angularEnvelope x := by
  unfold Angular.envelope Peak.angularEnvelope
  congr 1
  congr 1
  funext t
  unfold Angular.reward
  ring

/-- The two-dimensional shell definition is the same diagnostic cost used by
the mixed peak certificate, in the original worked covariance design. -/
theorem nominalAgrees (H : Sym) (f : Bool) (B : ℝ) :
    nominal H f B = Peak.nominalCost H.mat (coord f) B := by
  unfold nominal Angular.nominal Peak.nominalCost
  rw [envelopeAgrees]
  simp only [Peak.z,Peak.diagPrecision,Peak.traceTwo]
  cases f <;>
    norm_num [central,z,form,pairing,coord,colX,colY,colDiag,precision,covariance,Sym.det,Sym.mat,
      Peak.C,Peak.diagnostic,Peak.G,Peak.sym3,Gram.loss,Matrix.mulVec,dotProduct,
      Fin.sum_univ_two,Matrix.det_fin_two] <;> ring_nf

theorem positiveMatrix {H : Sym} (h : H.Pos) : H.mat.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · apply isHermitian_iff_isSymm.2
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro w hw
    have hu : w 0≠0 ∨ w 1≠0 := by
      by_contra! hzero
      apply hw
      funext i
      fin_cases i <;> simp [hzero]
    have hpos := formPositive h hu
    simp [Sym.mat,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    unfold form at hpos
    nlinarith only [hpos]

theorem competingIsMinimum {H : Sym} (hh : H.Pos) (f : Bool) :
    IsLeast (nominal H f '' Ici 0) (competing H f) :=
  (Angular.profiled (central H) zero_lt_one (columnPos f) (formPositive hh (columnNonzero f)).le).2

/-- The same set of squared lengths, quantified directly over positive-definite
matrices and unrestricted nonnegative competing squared lengths. -/
def matrixFeasible (f : Bool) : Set ℝ :=
  {B | 0 ≤ B ∧ ∃ M : Peak.M2, M.PosDef ∧ Peak.nominalCost M (coord f) B ≤ 1 ∧
    ∃ b ∈ Ici (0:ℝ), Peak.nominalCost M (coord (!f)) b ≤ 1}

theorem feasible_eq_matrixFeasible (f : Bool) : feasible f = matrixFeasible f := by
  ext B
  constructor
  · rintro ⟨hb,H,hh,hn,hj⟩
    obtain ⟨b,hb',eq⟩ := (competingIsMinimum hh (!f)).1
    exact ⟨hb,H.mat,positiveMatrix hh,(nominalAgrees H f B) ▸ hn,b,hb',
      (nominalAgrees H (!f) b) ▸ eq.symm ▸ hj⟩
  · rintro ⟨hb,M,hm,hn,b,hb',hj⟩
    obtain ⟨H,hh,rfl⟩ := matrixCoversAll hm
    rw [← nominalAgrees] at hn hj
    exact ⟨hb,H,hh,hn,((competingIsMinimum hh (!f)).2 (mem_image_of_mem _ hb')).trans hj⟩

end ConfidenceBalls.Contact.Diagnostic
