module

public import ConfidenceBalls.ContactGaussianTheorem

/-! Strict convexity and uniqueness of the diagnostic at the boundary.
A fixed bias and a supporting normal determine the tilted covariance and
therefore the diagnostic it realizes. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

omit [DecidableEq ι] in
private theorem trace_sq_pos {D : Matrix ι ι ℝ} (hD : D.IsSymm) (hne : D≠0) : 0<(D*D).trace := by
  obtain ⟨i,j,hij⟩ : ∃i j,D i j≠0 := by
    by_contra! h
    exact hne (Matrix.ext h)
  have he : (D*D).trace=∑i,∑j,(D i j)^2 := by
    change (∑i,∑j,D i j*D j i)=_
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by rw [hD.apply i j,sq]
  rw [he]
  apply Finset.sum_pos' (fun r _=>Finset.sum_nonneg fun k _=>sq_nonneg _)
  exact ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun k _=>sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hij⟩⟩

theorem rank_normal_unique (a : η) {G H C : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (e : ι→ℝ) (hC : C.IsSymm)
    (hs : ∀ X : Matrix ι ι ℝ,X.PosDef →
      rankRate η τ G e b H+((C*X).trace-(C*H).trace)≤rankRate η τ G e b X) :
    C=normalAt τ b (rankRoot τ b G H e) G H e := by
  let A (X : Matrix ι ι ℝ):=normalAt τ b (rankRoot τ b G X e) G X e
  have hk:=(positiveRoot_spec hτ hb (Gram.loss_nonneg hH.posSemidef (G⁻¹*ᵥe))).1
  have hA : (A H).IsSymm:=dualNormal_symm hG (dual_precision_pos hτ hb hk hH _)
  by_contra hne
  let D:=C-A H
  have hd : D.IsSymm:=hC.sub hA
  have ht:=trace_sq_pos hd (sub_ne_zero.mpr hne)
  obtain ⟨W,hW⟩:=symmetric_path hH hd
  let V (t : ℝ):=D+t • W
  let X (t : ℝ):=H+t • V t
  have vx : Tendsto V (𝓝 0) (𝓝 D) := by simpa [V] using ((show Continuous V by unfold V;fun_prop).continuousAt (x := 0)).tendsto
  have tx : Tendsto X (𝓝 0) (𝓝 H) := by simpa [X] using ((show Continuous X by unfold X V;fun_prop).continuousAt (x := 0)).tendsto
  have hz : ((A H-C)*D).trace<0 := by
    rw [show A H-C= -D by dsimp [D];abel,Matrix.neg_mul,trace_neg]
    exact neg_neg_of_pos ht
  have ha : Tendsto (fun t=>A (X t)-C) (𝓝 0) (𝓝 (A H-C)) :=
    ((rank_normal_continuous hτ hb G hH e).tendsto.comp tx).sub_const C
  have hneg : ∀ᶠ t in 𝓝 0, ((A (X t)-C)*V t).trace<0 :=
    (continuous_id.matrix_trace.continuousAt.tendsto.comp (ha.mul vx)).eventually (gt_mem_nhds hz)
  have pos : ∀ᶠ t : ℝ in 𝓝[>]0, 0<t:=self_mem_nhdsWithin
  obtain ⟨t,ht,hy,hv⟩:=(pos.and ((hW.and hneg).filter_mono nhdsWithin_le_nhds)).exists
  have hh:=hs (X t) hy
  have hu:=rank_affine_support a hτ hb hG hy e H hH b hb
  change _+((A (X t)*H).trace-(A (X t)*X t).trace)+_*(b-b)≤_ at hu
  have step (P : Matrix ι ι ℝ) : (P*(X t)).trace=(P*H).trace+t*(P*V t).trace := by
    dsimp only [X];rw [Matrix.mul_add,trace_add,Matrix.mul_smul,trace_smul,smul_eq_mul]
  rw [step] at hh
  rw [step,sub_self,mul_zero,add_zero] at hu
  rw [Matrix.sub_mul,trace_sub] at hv
  nlinarith only [hh,hu,mul_neg_of_pos_of_neg ht hv]

theorem rank_normal_injective {G H K : Matrix ι ι ℝ} (hH : H.PosDef) (hK : K.PosDef)
    {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (e : ι→ℝ)
    (he : normalAt τ b (rankRoot τ b G H e) G H e=normalAt τ b (rankRoot τ b G K e) G K e) :
    H=K := by
  let p:=G⁻¹*ᵥe
  let W (X : Matrix ι ι ℝ):=dualPrecision τ b (rankRoot τ b G X e) X p
  have hw : W H=W K := by
    rw [← dualNormal_domain G (W H),← dualNormal_domain G (W K)]
    exact congrArg (fun A : Matrix ι ι ℝ=>G⁻¹-(2*(1:ℝ)) • A) he
  have mc (X : Matrix ι ι ℝ) (hx : X.PosDef) : X=tiltedDiagnostic τ b (W X)⁻¹ ((W X)⁻¹*ᵥp) := by
    obtain ⟨hk,heq⟩:=positiveRoot_spec hτ hb (Gram.loss_nonneg hx.posSemidef p)
    exact (diagnostic_solution hτ hb hk hx p heq).1
  calc
    H=_ := mc H hH
    _=_ := congrArg (fun S : Matrix ι ι ℝ=>tiltedDiagnostic τ b S⁻¹ (S⁻¹*ᵥp)) hw
    _=K := (mc K hK).symm

/-- Two distinct positive definite diagnostics at a fixed squared bias give a
strict gain on every open segment. -/
theorem rank_strictly_convex (a : η) {G : Matrix ι ι ℝ} (hG : G.PosDef) {τ b : ℝ}
    (hτ : 0<τ) (hb : 0≤b) (e : ι→ℝ) :
    StrictConvexOn ℝ {H : Matrix ι ι ℝ | H.PosDef} (rankRate η τ G e b) := by
  refine ⟨convex_spd,?_⟩
  intro X hx Y hy hxy s t hs ht hst
  let Z:=s • X+t • Y
  have hz : Z.PosDef:=(convex_spd (ι := ι)) hx hy hs.le ht.le hst
  let A:=normalAt τ b (rankRoot τ b G Z e) G Z e
  have hk:=(positiveRoot_spec hτ hb (Gram.loss_nonneg hz.posSemidef (G⁻¹*ᵥe))).1
  have hA : A.IsSymm:=dualNormal_symm hG (dual_precision_pos hτ hb hk hz _)
  let F:=rankRate η τ G e b
  let lin (P : Matrix ι ι ℝ):=F Z+((A*P).trace-(A*Z).trace)
  have lo (P : Matrix ι ι ℝ) (hp : P.PosDef) : lin P≤F P := by
    simpa [lin,F,A] using rank_affine_support a hτ hb hG hz e P hp b hb
  have he : s*lin X+t*lin Y=F Z := by
    have hz' : (A*Z).trace=s*(A*X).trace+t*(A*Y).trace := by
      dsimp only [Z];rw [Matrix.mul_add,trace_add,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul];rfl
    dsimp only [lin];linear_combination -hz'+(F Z-(A*Z).trace)*hst
  change F Z<s*F X+t*F Y
  by_contra! hn
  have exactX : F X=lin X := by
    apply le_antisymm _ (lo X hx)
    by_contra! hc
    linarith only [hn,he,mul_lt_mul_of_pos_left hc hs,mul_le_mul_of_nonneg_left (lo Y hy) ht.le]
  have exactY : F Y=lin Y := by
    apply le_antisymm _ (lo Y hy)
    by_contra! hc
    linarith only [hn,he,mul_lt_mul_of_pos_left hc ht,mul_le_mul_of_nonneg_left (lo X hx) hs.le]
  have nrm (V : Matrix ι ι ℝ) (hV : V.PosDef) (hF : F V=lin V) :
      A=normalAt τ b (rankRoot τ b G V e) G V e := by
    apply rank_normal_unique a hG hV hτ hb e hA
    intro P hP
    change F V+((A*P).trace-(A*V).trace)≤F P
    rw [hF];dsimp only [lin]
    linarith only [show F Z+((A*P).trace-(A*Z).trace)≤F P from lo P hP]
  exact hxy (rank_normal_injective hx hy hτ hb e ((nrm X hx exactX).symm.trans (nrm Y hy exactY)))

end
end ConfidenceBalls.Contact
