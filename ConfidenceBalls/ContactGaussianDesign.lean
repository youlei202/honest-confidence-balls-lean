module

public import ConfidenceBalls.ContactGaussianPoint

/-! The two Gaussian normal matrices, the relative tilt and the length
derivative as functions of the design and dimension ratio. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

def nominalMatrix (v : ℝ) (G : DiagnosticMatrix) (i j : Fin 2) :=
  let H:=point v G i j
  let b:=squaredContact v G i j
  normalAt v b (rankRoot v b G H (registry i)) G H (registry i)

def competingMatrix (v : ℝ) (G : DiagnosticMatrix) (i j : Fin 2) :=
  let H:=point v G i j
  normalAt v (freeLength v G H (registry j)) (freeRoot v G H (registry j)) G H (registry j)

def tiltRatio (v : ℝ) (G : DiagnosticMatrix) (i j : Fin 2) :=
  let A:=nominalMatrix v G i j
  (-(competingMatrix v G i j*A).trace)/(A*A).trace

def cutHeight (v : ℝ) (G : DiagnosticMatrix) (i j : Fin 2) := (nominalMatrix v G i j*point v G i j).trace

private theorem matching_root {τ b t k : ℝ} (hτ : 0<τ) (hb : 0≤b) (ht : 0≤t)
    (hk : 0<k) (he : k^2=τ*k+b*t) : positiveRoot τ b t=k := by
  obtain ⟨hl,hh⟩:=positiveRoot_spec hτ hb ht
  let l:=positiveRoot τ b t
  change 0<l at hl
  change l^2=τ*l+b*t at hh
  have hkτ : τ≤k := by
    by_contra! h
    nlinarith only [mul_lt_mul_of_pos_right h hk,he,mul_nonneg hb ht]
  have hprod : (l-k)*(l+k-τ)=0 := by linear_combination hh-he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right ((show 0<l+k-τ by linarith).ne'))

private theorem free_le_rank {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]
    (a : η) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (e : ι→ℝ) :
    freeRate η τ G e H≤rankRate η τ G e b H := by
  apply le_csInf (show {z : ℝ | orbitAccept η G τ z H (spike b e)}.Nonempty from admissible_factor a hH hb e)
  intro z hz
  exact csInf_le ⟨0,fun _ ⟨_,_,hv⟩=>accepted_nonneg hτ hG hv⟩ ⟨b,hb,hz⟩

theorem design_certificate {G : DiagnosticMatrix} (hG : G.PosDef) {v : ℝ} (hv : 0<v)
    (i j : Fin 2) (hij : i≠j) :
    ∃ c : SupportingContact {H : DiagnosticMatrix | H.PosDef}
      (fun z=>rankRate (Fin 2) v G (registry i) z.2 z.1) (freeRate (Fin 2) v G (registry j)),
    c.point=point v G i j ∧ c.bias=squaredContact v G i j ∧
    (∀ H : DiagnosticMatrix, H.PosDef → c.score H=(nominalMatrix v G i j*H).trace) ∧
    c.ratio=tiltRatio v G i j ∧
    c.slope= -biasCoeff G (tiltedCov G (nominalMatrix v G i j) 1) (registry i) := by
  obtain ⟨c,hc,hb⟩:=registryContact hG hv i j hij
  have hgp:= (paper_contact_geometry hG hv i j hij).2.1
  have hp:=point_spec hG hv i j hij
  have hpt : c.point=point v G i j := by
    rw [hb] at hc
    exact hgp.unique ⟨hc.1,hc.2.2.1,hc.2.2.2⟩ ⟨hp.1,hp.2.2.1,hp.2.2.2⟩
  let H:=point v G i j
  let b:=squaredContact v G i j
  let e:=registry i
  let f:=registry j
  let A:=nominalMatrix v G i j
  let B:=competingMatrix v G i j
  have hH : H.PosDef:=hp.1
  have hb' : 0<b:=by simpa only [b,← hb] using c.bias_pos
  have hf : f≠0:=by intro hz;have hh:=congrFun hz j;simp [f,registry] at hh
  obtain ⟨P,hP,hsc⟩:=symmetric_normal c.score
  have hn : P=A := by
    apply rank_normal_unique (0 : Fin 2) hG hH hv hb'.le e hP
    intro X hx
    have hh:=c.nominal_support X hx b hb'.le
    rw [hsc X hx,hsc _ c.point_mem,hb,hpt,sub_self,mul_zero,add_zero] at hh
    have he:=c.nominal_eq
    change rankRate (Fin 2) v G e c.bias c.point=1 at he
    rw [hb,hpt] at he
    rw [he];exact hh
  subst P
  have hB : (-c.ratio) • A=B := by
    let u:=freeLength v G H f
    let k:=freeRoot v G H f
    obtain ⟨hk,hu,he,_,_⟩:=freeRoot_spec hv hG hH hf
    have hr : rankRoot v u G H f=k:=matching_root hv hu (Gram.loss_nonneg hH.posSemidef _) hk he
    change -c.ratio • A=normalAt v u k G H f
    rw [← hr]
    apply rank_normal_unique (0 : Fin 2) hG hH hv hu f (hP.smul _)
    intro X hx
    have hh:=c.competing_support X hx
    rw [hsc X hx,hsc _ c.point_mem,hpt] at hh
    have h1:= (free_affine_support (0 : Fin 2) hv hG hH hf).1
    have heq:=c.competing_eq
    rw [hpt] at heq
    change freeRate (Fin 2) v G f H=1 at heq
    change freeRate (Fin 2) v G f H=rankRate (Fin 2) v G f u H at h1
    rw [← h1,heq,Matrix.smul_mul,Matrix.smul_mul,trace_smul,trace_smul]
    have hu':=free_le_rank (0 : Fin 2) hG hx hv hu f
    change 1+((-c.ratio)*(A*X).trace-(-c.ratio)*(A*H).trace)≤_
    linarith only [hh,hu']
  have hne:= (contact_domain c 0 hv hG hP hsc).1
  have htr : 0<(A*A).trace := by
    by_contra! ht
    have hz : (Aᵀ*A).trace=0:=by rw [hP.eq];exact le_antisymm ht (by
      have hh:=(Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg
      simpa only [conjTranspose_eq_transpose_of_trivial,hP.eq] using hh)
    have hpos:=show 0<(A*A).trace from by
      have hs : ∃ k l,A k l≠0:=by by_contra! h;exact hne (Matrix.ext h)
      obtain ⟨k,l,hn'⟩:=hs
      change 0<∑r,∑s,A r s*A s r
      apply Finset.sum_pos' (fun r _=>Finset.sum_nonneg fun s _=>by rw [hP.apply r s];exact mul_self_nonneg _)
      refine ⟨k,Finset.mem_univ _,Finset.sum_pos' (fun s _=>by rw [hP.apply k s];exact mul_self_nonneg _) ⟨l,Finset.mem_univ _,?_⟩⟩
      rw [hP.apply k l];exact mul_self_pos.mpr hn'
    linarith
  have hr : tiltRatio v G i j=c.ratio := by
    change -(B*A).trace/(A*A).trace=c.ratio
    rw [← hB,Matrix.smul_mul,trace_smul,smul_eq_mul];field_simp
  obtain ⟨hu,_⟩:=tangent_cumulants c 0 hv hG hP hsc
  have eqn:=(tangent_equalities c 0 hv hG hP hsc).1
  let E:=biasCoeff G (tiltedCov G A 1) e
  have h₀:=hu 0 le_rfl
  have h₂:=hu (c.bias+1) (by linarith [c.bias_pos])
  change c.score c.point-(v*centralCoeff G (tiltedCov G A 1)+c.bias*E)=1 at eqn
  change _+0*E≤_ at h₀
  change _+(c.bias+1)*E≤_ at h₂
  have hs : E+c.slope=0 := by
    apply le_antisymm
    · linarith only [h₂,eqn]
    · apply nonneg_of_mul_nonneg_right _ c.bias_pos
      nlinarith only [h₀,eqn]
  exact ⟨c,hpt,hb,hsc,hr.symm,by linarith only [hs]⟩

end
end ConfidenceBalls.Contact
