module

public import ConfidenceBalls.ContactGaussianDomination

/-! A density cap for varying two-column Gaussian quadratic scores.
The lower bound on a nonzero eigenvalue is expressed through a continuous
trace, so the same constant works in a neighborhood of a contact design. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

abbrev ScoreMatrix:=Matrix (Fin 2) (Fin 2) ℝ

def scoreEnergy (G A : ScoreMatrix):=(A*G*A*G).trace

private theorem score_spectrum {G A B : ScoreMatrix} {v : Fin 2→ℝ}
    (hB : B*Bᵀ=G) (he : Bᵀ*A*B=diagonal v) :
    scoreEnergy G A=(v 0)^2+(v 1)^2 := by
  calc
    _=((A*B*Bᵀ*A*B)*Bᵀ).trace:=by rw [scoreEnergy,← hB];simp only [Matrix.mul_assoc]
    _=(Bᵀ*(A*B*Bᵀ*A*B)).trace:=Matrix.trace_mul_comm ..
    _=((Bᵀ*A*B)*(Bᵀ*A*B)).trace:=by simp only [Matrix.mul_assoc]
    _=(v 0)^2+(v 1)^2:=by rw [he,Matrix.diagonal_mul_diagonal];simp [Matrix.trace,Fin.sum_univ_two,sq]

theorem scoreEnergy_pos {G A : ScoreMatrix} (hG : G.PosDef) (hA : A.IsSymm) (ha : A≠0) : 0<scoreEnergy G A := by
  obtain ⟨B,v,j,hB,he,hj⟩:=quadratic_factor hG hA ha
  rw [score_spectrum hB he]
  fin_cases j <;> first | exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hj) (sq_nonneg _)
                         | exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hj)

private theorem score_density_at {G A B : ScoreMatrix} {v : Fin 2→ℝ} {j : Fin 2}
    (hG : G.PosDef) (hB : B*Bᵀ=G) (he : Bᵀ*A*B=diagonal v) (hj : v j≠0) {c : ℝ} (hc : 0<c)
    (d : ℕ) {L : ℝ} (hL : 0<L) (hd : c*L≤((d:ℝ)-2-2)/2) (M : Matrix (Fin d) (Fin 2) ℝ) :
    scoreLaw G A M≤ENNReal.ofReal ((1/(2*|v j|)*exp 1/√c)/√L) • volume := by
  let m:=d-2
  have hd' : 2<d:=by exact_mod_cast (show (2:ℝ)<(d:ℝ) by nlinarith only [mul_pos hc hL,hd])
  have hm : 0<m:=Nat.sub_pos_of_lt hd'
  have heq : d=2+m:=by dsimp only [m];omega
  let _ : NeZero m:=⟨by omega⟩
  obtain ⟨U,hR,hL',hM⟩:=support_rotation M 2 m (by simp) (by simpa only [Fintype.card_fin] using heq)
  apply remove_mean_rows hG hB M U hL' hR hM
  apply central_score_domination hB he hj hc hL
  have heq' : (d:ℝ)=2+(m:ℝ):=by exact_mod_cast heq
  simp only [Fintype.card_fin];linarith only [heq',hd]

theorem moving_score_density {G A : ScoreMatrix} (hG : G.PosDef) (hA : A.IsSymm)
    (ha : A≠0) {g c : ℝ} (hg : 0<g) (hc : 0<c) (hE : 2*g^2≤scoreEnergy G A)
    (d : ℕ) {L : ℝ} (hL : 0<L) (hd : c*L≤((d:ℝ)-2-2)/2) (M : Matrix (Fin d) (Fin 2) ℝ) :
    scoreLaw G A M≤ENNReal.ofReal ((1/(2*g)*exp 1/√c)/√L) • volume := by
  obtain ⟨B,v,_,hB,he,_⟩:=quadratic_factor hG hA ha
  have h : ∃j : Fin 2,g≤|v j|:=by
    by_contra! h
    have h₀:=mul_self_lt_mul_self (abs_nonneg _) (h 0)
    have h₁:=mul_self_lt_mul_self (abs_nonneg _) (h 1)
    rw [abs_mul_abs_self] at h₀ h₁
    rw [score_spectrum hB he] at hE
    nlinarith only [hE,h₀,h₁]
  obtain ⟨j,hj⟩:=h
  have hp:=hg.trans_le hj
  apply (score_density_at hG hB he (abs_pos.mp hp) hc d hL hd M).trans
  intro S
  change ENNReal.ofReal _*volume S≤ENNReal.ofReal _*volume S
  gcongr

theorem locally_uniform_score {α : Type*} {l : Filter α} {G A : ScoreMatrix}
    (hG : G.PosDef) (hA : A.IsSymm) (ha : A≠0) {Gs As : α→ScoreMatrix}
    (hg : Tendsto Gs l (𝓝 G)) (hAs : Tendsto As l (𝓝 A))
    (hpd : ∀ᶠ n in l,(Gs n).PosDef) (hs : ∀ᶠ n in l,(As n).IsSymm) {c : ℝ} (hc : 0<c) :
    ∃C>0,∀ᶠ n in l,∀ (d : ℕ) (L : ℝ),0<L → c*L≤((d:ℝ)-2-2)/2 → ∀M : Matrix (Fin d) (Fin 2) ℝ,
      scoreLaw (Gs n) (As n) M≤ENNReal.ofReal (C/√L) • volume := by
  have hp:=scoreEnergy_pos hG hA ha
  let g:=√(scoreEnergy G A/4)
  have hg' : 0<g:=sqrt_pos.mpr (by positivity)
  have heq : g^2=scoreEnergy G A/4:=sq_sqrt (by positivity)
  have he : Tendsto (fun n=>scoreEnergy (Gs n) (As n)) l (𝓝 (scoreEnergy G A)):=
    continuous_id.matrix_trace.continuousAt.tendsto.comp (((hAs.mul hg).mul hAs).mul hg)
  refine ⟨1/(2*g)*exp 1/√c,by positivity,?_⟩
  filter_upwards [hpd,hs,hAs.eventually (eventually_ne_nhds ha),he.eventually (le_mem_nhds (half_lt_self hp))] with n hn hsym hne henergy
  exact fun d L hL hd M=>moving_score_density hn hsym hne hg' hc (by linarith only [heq,henergy]) d hL hd M

end
end ConfidenceBalls.Contact
