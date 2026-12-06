module

public import ConfidenceBalls.ContactThinPair
public import ConfidenceBalls.ContactWindowDensity

/-! A common thin box for an arbitrary positive definite covariance
and nonzero symmetric score on two diagnostic columns. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

def axisRows {d : ℕ} (p : (Fin d→ℝ)×(Fin d→ℝ)) : Matrix (Fin 2) (Fin d) ℝ:=![p.1,p.2]

def pairData {d : ℕ} (B : ScoreMatrix) (p : (Fin d→ℝ)×(Fin d→ℝ)):=color B (axisRows p)ᵀ

theorem pairData_law {d : ℕ} (B : ScoreMatrix) :
    let μ:=GaussianNorm.law (0 : Fin d→ℝ)
    MeasurePreserving (pairData (d:=d) B) (μ.prod μ) (rows (Fin d) (B*Bᵀ)) := by
  let V:=Fin d→ℝ
  let μ:=GaussianNorm.law (0 : V)
  let e:=MeasurableEquiv.piFinTwo (fun _ : Fin 2=>V)
  have he : MeasurePreserving e (rows (Fin 2) (1:Matrix (Fin d) (Fin d) ℝ)) (μ.prod μ):=by
    simp only [rows,row_white];exact measurePreserving_piFinTwo (fun _ : Fin 2=>μ)
  have h:=((color_rows (ρ:=Fin d) B).comp (transpose_white (ρ:=Fin d) (ι:=Fin 2))).comp he.symm
  exact h

theorem transformed_scatter {d : ℕ} (B : ScoreMatrix) (p : (Fin d→ℝ)×(Fin d→ℝ)) :
    scatter (pairData B p)-(d:ℝ)•(B*Bᵀ)=B*((axisRows p)*(axisRows p)ᵀ-(d:ℝ)•1)*Bᵀ := by
  let U:=axisRows p
  change scatter (color B Uᵀ)-_=_
  have hm : Matrix.of (color B Uᵀ)=Uᵀ*Bᵀ:=color_matrix B (fun r j=>U j r)
  rw [scatter_matrix,hm]
  change ((Uᵀ*Bᵀ)ᵀ)*(Uᵀ*Bᵀ)-_=_
  rw [transpose_mul,transpose_transpose,transpose_transpose,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  simp only [Matrix.mul_assoc,U]

private theorem pair_entries {d : ℕ} {a b : ℝ} {p : (Fin d→ℝ)×(Fin d→ℝ)} (hp : p∈pairBox a b) :
    let T:=axisRows p*(axisRows p)ᵀ-(d:ℝ)•1
    |a*T 0 0+b*T 1 1|≤max |a| |b| ∧ ∀i j, |T i j|≤pairWidth*√(d:ℝ) := by
  let T:=axisRows p*(axisRows p)ᵀ-(d:ℝ)•1
  have eu (i j : Fin 2) : (axisRows p*(axisRows p)ᵀ) i j=axisRows p i ⬝ᵥ axisRows p j:=rfl
  have h₀ : T 0 0=GaussianNorm.normSq p.1-(d:ℝ):=by dsimp only [T];rw [Matrix.sub_apply,eu];simp [axisRows,dotProduct,GaussianNorm.normSq,pow_two]
  have h₁ : T 1 1=GaussianNorm.normSq p.2-(d:ℝ):=by dsimp only [T];rw [Matrix.sub_apply,eu];simp [axisRows,dotProduct,GaussianNorm.normSq,pow_two]
  have h₂ : T 0 1=p.1 ⬝ᵥ p.2:=by dsimp only [T];rw [Matrix.sub_apply,eu];simp [axisRows]
  have h₃ : T 1 0=p.1 ⬝ᵥ p.2:=by dsimp only [T];rw [Matrix.sub_apply,eu,dotProduct_comm p.1];simp [axisRows]
  change |a*T 0 0+b*T 1 1|≤_ ∧ ∀i j,|T i j|≤_
  rw [h₀,h₁]
  exact ⟨hp.1,fun i j=>by fin_cases i <;> fin_cases j <;> first | exact h₀ ▸ hp.2.1 | exact h₁ ▸ hp.2.2.1 | exact h₂ ▸ hp.2.2.2 | exact h₃ ▸ hp.2.2.2⟩

private theorem color_entry_bound {B T : ScoreMatrix} {w : ℝ} (hT : ∀i j,|T i j|≤w) (i j : Fin 2) :
    |(B*T*Bᵀ) i j|≤4*(B*Bᵀ).trace*w := by
  let g:=(B*Bᵀ).trace
  have hg : g=(B 0 0)^2+(B 0 1)^2+(B 1 0)^2+(B 1 1)^2:=by simp [g,trace,Matrix.mul_apply,Fin.sum_univ_two,sq];ring
  have entry (s t : Fin 2) : (B s t)^2≤g:=by rw [hg];fin_cases s <;> fin_cases t <;> norm_num at * <;> nlinarith only [sq_nonneg (B 0 0),sq_nonneg (B 0 1),sq_nonneg (B 1 0),sq_nonneg (B 1 1)]
  have pair (s t : Fin 2) : |B i s| * |B j t|≤g:=by
    have hh:=sq_nonneg (|B i s|-|B j t|);rw [sub_sq,sq_abs,sq_abs] at hh
    nlinarith only [hh,entry i s,entry j t]
  have term (s t : Fin 2) : |B i s*T s t*B j t|≤g*w:=by
    simp only [abs_mul]
    rw [mul_right_comm];exact mul_le_mul (pair s t) (hT s t) (abs_nonneg _) ((sq_nonneg _).trans (entry i s))
  have he : (B*T*Bᵀ) i j=∑t,∑s,B i s*T s t*B j t:=by simp only [Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  rw [he]
  calc
    _≤∑t : Fin 2,∑s : Fin 2,|B i s*T s t*B j t|:=(Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun t _=>Finset.abs_sum_le_sum_abs ..)
    _≤∑_ : Fin 2,∑_ : Fin 2,g*w:=Finset.sum_le_sum fun t _=>Finset.sum_le_sum fun s _=>term s t
    _=4*(B*Bᵀ).trace*w:=by simp;ring

def unscaledBox (d : ℕ) (Q A : ScoreMatrix) : Set (Fin d→Fin 2→ℝ) :=
  {X | let Y:=scatter X-(d:ℝ)•Q
       |(A*Y).trace|≤√(scoreEnergy Q A) ∧ ∀i j,|Y i j|≤4*Q.trace*pairWidth*√(d:ℝ)}

theorem measurable_unscaledBox (d : ℕ) (Q A : ScoreMatrix) : MeasurableSet (unscaledBox d Q A):=by
  simp only [unscaledBox,Set.ofPred_and,Set.ofPred_forall];apply MeasurableSet.inter
  · exact measurableSet_le (by simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.sub_apply,scatter_entry];fun_prop) measurable_const
  · exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>measurableSet_le (by simp only [Matrix.sub_apply,scatter_entry];fun_prop) measurable_const

theorem unscaled_box_mass {k : ℕ} (hk : 2<k) (hs : 2*thinWidth≤√(k:ℝ)) {Q A : ScoreMatrix}
    (hQ : Q.PosDef) (hA : A.IsSymm) (ha : A≠0) :
    ENNReal.ofReal (pairMass/√(k:ℝ))≤rows (Fin (k+1)) Q (unscaledBox (k+1) Q A) := by
  obtain ⟨B,v,j,hB,he,hj⟩:=quadratic_factor hQ hA ha
  have hn : v 0≠0 ∨ v 1≠0:=by fin_cases j <;> tauto
  have mp:=pairData_law (d:=k+1) B
  rw [hB] at mp
  rw [←mp.map_eq,Measure.map_apply mp.measurable (measurable_unscaledBox ..)]
  apply (pair_box_mass hk hs hn).trans (measure_mono ?_)
  intro p hp
  let T:=axisRows p*(axisRows p)ᵀ-((k+1:ℕ):ℝ)•1
  have ht:=pair_entries hp
  change |v 0*T 0 0+v 1*T 1 1|≤_ ∧ ∀i j,|T i j|≤_ at ht
  change |(A*(scatter (pairData B p)-((k+1:ℕ):ℝ)•Q)).trace|≤_ ∧ ∀i j,|(scatter (pairData B p)-((k+1:ℕ):ℝ)•Q) i j|≤_
  rw [←hB,transformed_scatter]
  constructor
  · change |(A*(B*T*Bᵀ)).trace|≤_
    have heq : (A*(B*T*Bᵀ)).trace=(diagonal v*T).trace:=by
      calc
        _=((A*B*T)*Bᵀ).trace:=by simp only [Matrix.mul_assoc]
        _=(Bᵀ*(A*B*T)).trace:=trace_mul_comm ..
        _=(diagonal v*T).trace:=by rw [←he];simp only [Matrix.mul_assoc]
    rw [heq,show (diagonal v*T).trace=v 0*T 0 0+v 1*T 1 1 by simp [trace,Fin.sum_univ_two,diagonal_mul],
      score_spectrum rfl he]
    apply ht.1.trans
    exact max_le ((le_sqrt (abs_nonneg _) (by positivity)).mpr (by rw [sq_abs];linarith only [sq_nonneg (v 1)]))
      ((le_sqrt (abs_nonneg _) (by positivity)).mpr (by rw [sq_abs];linarith only [sq_nonneg (v 0)]))
  · intro i j
    exact (color_entry_bound ht.2 i j).trans_eq (by ring)

end
end ConfidenceBalls.Contact
