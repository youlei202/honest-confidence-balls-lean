module

public import ConfidenceBalls.RawCovDirections
public import Mathlib.Analysis.Matrix.Order

/-! Covariance reconstruction from finitely many projected variances, for
the repeated study block. The entries are observable from paired raw rows;
arbitrary dependence among the studies is permitted. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

noncomputable section

abbrev ShapeDirections (b : ℕ) := Fin b ⊕ (Fin b×Fin b)

def studyDirection {b : ℕ} {Ω : Type*} (X : Fin b→Ω→ℝ) : ShapeDirections b→Ω→ℝ
  | .inl i => X i
  | .inr (i,j) => fun z => X i z+X j z

def rebuild {b : ℕ} (v : ShapeDirections b→ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  fun i j => (v (.inr (i,j))-v (.inl i)-v (.inl j))/2

def shapePilot {b : ℕ} {Ω : Type*} (m k : ℕ) (T : ℝ) (X : Fin b→Ω→ℝ)
    (z : Fin (2*k+1)→Fin m→Ω×Ω) :=
  rebuild (fun j => pairPilot m k T (studyDirection X j) z)

theorem measurable_shapePilot {b : ℕ} {Ω : Type*} [MeasurableSpace Ω] (m k : ℕ) (T : ℝ)
    {X : Fin b→Ω→ℝ} (hX : ∀j,Measurable (X j)) : Measurable (shapePilot m k T X) := by
  have H (j : ShapeDirections b) : Measurable (studyDirection X j) := by
    rcases j with i|⟨i,j⟩
    · exact hX _
    · exact (hX i).add (hX j)
  have hh (j : ShapeDirections b) := measurable_pairPilot m k T (H j)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  unfold shapePilot rebuild
  fun_prop

theorem rebuild_variance {b : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin b→Ω→ℝ) (hX : ∀i,MemLp (X i) 2 P) :
    rebuild (fun j => variance (studyDirection X j) P) = (fun i j => covariance (X i) (X j) P) := by
  ext i j
  change (variance (fun x => X i x+X j x) P-variance (X i) P-variance (X j) P)/2=_
  rw [variance_fun_add (hX i) (hX j)]
  ring

theorem rebuild_lipschitz {b : ℕ} (v w : ShapeDirections b→ℝ) {ε : ℝ}
    (h : ∀j, |v j-w j|≤ε) (i j : Fin b) :
    |rebuild v i j-rebuild w i j|≤3*ε/2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (h (.inr (i,j)))
  obtain ⟨hil,hiu⟩ := abs_le.mp (h (.inl i))
  obtain ⟨hjl,hju⟩ := abs_le.mp (h (.inl j))
  unfold rebuild
  exact abs_le.mpr ⟨by linarith only [hl,hiu,hju],by linarith only [hu,hil,hjl]⟩

theorem shapePilot_entries {b : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0<m) (k : ℕ) (X : Fin b→Ω→ℝ) (hX : ∀i,Measurable (X i)) (hX₂ : ∀i,MemLp (X i) 2 P)
    (μ : ShapeDirections b→ℝ) {β q K T r : ℝ} (hβ : 0<β) (hβ' : β≤1) (hq : 2+2*β≤q)
    (hT : 0<T) (hr : 0<r) (hi : ∀j,Integrable (fun x => |studyDirection X j x-μ j|^q) P)
    (hM : ∀j,∫ x,|studyDirection X j x-μ j|^q ∂P≤K)
    (hsize : 16*(T^(1-β)*pairMomentConstant β K)≤(m:ℝ)*r^2) :
    let err := r+T^(-β)*pairMomentConstant β K
    pilotLaw (P.prod P) m k {x | ∃i j,3*err/2 < |shapePilot m k T X x i j-covariance (X i) (X j) P|}≤
      (b+b*b:ℝ≥0∞)*ENNReal.ofReal (exp (-(k:ℝ))) := by
  let f := studyDirection X
  have H (j : ShapeDirections b) : Measurable (f j) := by
    rcases j with i|⟨i,j⟩
    · exact hX _
    · exact (hX i).add (hX j)
  have H₂ (j : ShapeDirections b) : MemLp (f j) 2 P := by
    rcases j with i|⟨i,j⟩
    · exact hX₂ _
    · exact (hX₂ i).add (hX₂ j)
  have HH := simultaneous_pairPilot P hm k f μ H H₂ hβ hβ' hq hT hr hi hM hsize
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul] at HH
  apply (measure_mono _).trans HH
  intro x hx
  obtain ⟨i,j,hij⟩ := hx
  by_contra hno
  have hd (j : ShapeDirections b) : |pairPilot m k T (f j) x-variance (f j) P|≤r+T^(-β)*pairMomentConstant β K := by
    by_contra! h
    exact hno ⟨j,h⟩
  have he := rebuild_lipschitz _ _ hd i j
  have hcov := congrFun (congrFun (rebuild_variance P X hX₂) i) j
  rw [← hcov] at hij
  exact hij.not_ge he

def quadratic {b : ℕ} (A : Matrix (Fin b) (Fin b) ℝ) (u : Fin b→ℝ) :=
  ∑ i,∑ j, u i * A i j * u j

theorem entry_to_quadratic {b : ℕ} (A B : Matrix (Fin b) (Fin b) ℝ) (u : Fin b→ℝ)
    {ε : ℝ} (hε : 0≤ε) (h : ∀i j,|A i j-B i j|≤ε) :
    |quadratic A u-quadratic B u|≤(b:ℝ)*ε*(∑ i,u i^2) := by
  have hpoint (i j : Fin b) : |u i*(A i j-B i j)*u j|≤(ε/2)*(u i^2+u j^2) := by
    rw [abs_mul,abs_mul]
    have hg := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h i j) (abs_nonneg (u i))) (abs_nonneg (u j))
    apply hg.trans
    have H := mul_nonneg hε (sq_nonneg (|u i|-|u j|))
    nlinarith only [H,sq_abs (u i),sq_abs (u j),congrArg (fun x:ℝ => ε*x) (sq_abs (u i)),congrArg (fun x:ℝ => ε*x) (sq_abs (u j))]
  have hid : quadratic A u-quadratic B u=∑ i,∑ j,u i*(A i j-B i j)*u j := by
    simp only [quadratic,mul_sub,sub_mul,Finset.sum_sub_distrib]
  rw [hid]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => hpoint i j)))).trans_eq
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  ring

/-- A fixed positive lower eigenvalue turns the entrywise pilot error into
a relative quadratic-form error for every direction, including directions
depending on the pilot. -/
theorem relative_quadratic {b : ℕ} (A B : Matrix (Fin b) (Fin b) ℝ)
    {lo ε : ℝ} (hlo : 0<lo) (hε : 0≤ε) (h : ∀i j,|A i j-B i j|≤ε)
    (hbase : ∀u : Fin b→ℝ, lo*(∑ i,u i^2)≤quadratic B u) (u : Fin b→ℝ) :
    (1-(b:ℝ)*ε/lo)*quadratic B u≤quadratic A u ∧ quadratic A u≤(1+(b:ℝ)*ε/lo)*quadratic B u := by
  have hh := entry_to_quadratic A B u hε h
  have hg := mul_le_mul_of_nonneg_left ((le_div_iff₀ hlo).2 (by simpa only [mul_comm] using hbase u)) (mul_nonneg (Nat.cast_nonneg b) hε)
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  simp only [div_eq_mul_inv] at hg ⊢
  constructor <;> nlinarith only [hl,hu,hg]

end
end ConfidenceBalls.Raw
