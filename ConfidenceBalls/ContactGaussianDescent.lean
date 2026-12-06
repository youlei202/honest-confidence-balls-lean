module

public import ConfidenceBalls.ContactGaussianSupports

/-! Directional descent in the positive definite cone. The covariance path
is obtained by a congruence so it stays positive definite for small steps in
each symmetric direction, including directions with both signs. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

theorem symmetric_path {H D : Matrix ι ι ℝ} (hH : H.PosDef) (hD : D.IsSymm) :
    ∃ W : Matrix ι ι ℝ, ∀ᶠ t : ℝ in 𝓝 0, (H+t • (D+t • W)).PosDef := by
  let J:=(1/2:ℝ) • (D*H⁻¹)
  let F (t : ℝ):=(1:Matrix ι ι ℝ)+t • J
  let W:=J*H*Jᵀ
  have he : J*H=(1/2:ℝ) • D := by
    dsimp [J];rw [Matrix.smul_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),mul_one]
  have het:=congrArg Matrix.transpose he
  change (J*H)ᵀ=((1/2:ℝ) • D)ᵀ at het
  rw [transpose_mul,hH.isHermitian.isSymm.eq,Matrix.transpose_smul (1/2:ℝ) D,hD.eq] at het
  have hh (t : ℝ) : F t*H*(F t)ᵀ=H+t • (D+t • W) := by
    simp only [F,transpose_add,transpose_smul,transpose_one,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,he,het,smul_add,smul_smul,W]
    module
  have hdet : Tendsto (fun t : ℝ=>(F t).det) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ=>(F t).det) := by unfold F;fun_prop
    simpa [F] using (hc.continuousAt (x := 0)).tendsto
  refine ⟨W,?_⟩
  filter_upwards [hdet.eventually (eventually_ne_nhds one_ne_zero)] with t ht
  rw [← hh]
  exact congruence_posDef hH (Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)))

theorem continuousAt_normalAt {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (τ : ℝ) (G : Matrix ι ι ℝ) (e : ι→ℝ) {k b : Matrix ι ι ℝ→ℝ}
    (hk : ContinuousAt k H) (hb : ContinuousAt b H) (hn : k H≠0) :
    ContinuousAt (fun X=>normalAt τ (b X) (k X) G X e) H := by
  have hi:=continuousAt_matrix_inv H (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hH.det_pos.ne')
  unfold normalAt dualNormal dualPrecision
  exact (continuousAt_const (y := (1/2:ℝ))).smul ((continuousAt_const (y := G⁻¹)).sub
    (((continuousAt_const (y := τ)).smul hi).add ((hb.div hk hn).smul (continuousAt_const (y := vecMulVec (G⁻¹*ᵥe) (G⁻¹*ᵥe))))))

@[fun_prop] theorem continuous_signal (G : Matrix ι ι ℝ) (e : ι→ℝ) :
    Continuous (fun H=>signal G H e) := by
  let p:=G⁻¹*ᵥe
  change Continuous (fun H : Matrix ι ι ℝ=>∑i,p i*(∑j,H i j*p j))
  fun_prop

theorem rank_normal_continuous {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (G : Matrix ι ι ℝ)
    {H : Matrix ι ι ℝ} (hH : H.PosDef) (e : ι→ℝ) :
    ContinuousAt (fun X=>normalAt τ b (rankRoot τ b G X e) G X e) H := by
  have hk:= (positiveRoot_spec hτ hb (Gram.loss_nonneg hH.posSemidef (G⁻¹*ᵥe))).1
  apply continuousAt_normalAt hH τ G e _ continuousAt_const hk.ne'
  apply Continuous.continuousAt
  unfold rankRoot positiveRoot;fun_prop

theorem free_normal_continuous {τ : ℝ} (hτ : 0<τ) (G : Matrix ι ι ℝ)
    {H : Matrix ι ι ℝ} (hH : H.PosDef) (e : ι→ℝ) :
    ContinuousAt (fun X=>normalAt τ (freeLength τ G X e) (freeRoot τ G X e) G X e) H := by
  apply continuousAt_normalAt hH τ G e _ _ (ne_of_gt (hτ.trans_le (le_max_left ..)))
  · apply Continuous.continuousAt;unfold freeRoot;fun_prop
  · apply Continuous.continuousAt;unfold freeLength;fun_prop

/-- Two negative first-order changes provide a strict common feasible
diagnostic. Both rates are the shifted-factor Gaussian programs. -/
theorem diagnostic_descent (a : η) {G H D : Matrix ι ι ℝ} {e f : ι→ℝ} {τ b : ℝ}
    (hτ : 0<τ) (hb : 0≤b) (hG : G.PosDef) (hH : H.PosDef) (hf : f≠0) (hD : D.IsSymm)
    (hn : ((normalAt τ b (rankRoot τ b G H e) G H e)*D).trace<0)
    (hc : ((normalAt τ (freeLength τ G H f) (freeRoot τ G H f) G H f)*D).trace<0) :
    ∃ X : Matrix ι ι ℝ, X.PosDef ∧ rankRate η τ G e b X<rankRate η τ G e b H ∧
       freeRate η τ G f X<freeRate η τ G f H := by
  obtain ⟨W,hW⟩:=symmetric_path hH hD
  let V (t : ℝ):=D+t • W
  let X (t : ℝ):=H+t • V t
  let A (Y : Matrix ι ι ℝ):=normalAt τ b (rankRoot τ b G Y e) G Y e
  let B (Y : Matrix ι ι ℝ):=normalAt τ (freeLength τ G Y f) (freeRoot τ G Y f) G Y f
  have vx : Tendsto V (𝓝 0) (𝓝 D) := by simpa [V] using ((show Continuous V by unfold V;fun_prop).continuousAt (x := 0)).tendsto
  have tx : Tendsto X (𝓝 0) (𝓝 H) := by simpa [X] using ((show Continuous X by unfold X V;fun_prop).continuousAt (x := 0)).tendsto
  have hd {P : Matrix ι ι ℝ→Matrix ι ι ℝ} (hp : ContinuousAt P H) (hz : ((P H)*D).trace<0) :
      ∀ᶠ t in 𝓝 0, ((P (X t))*V t).trace<0 := by
    have hpt:=(hp.tendsto.comp tx).mul vx
    exact (continuous_id.matrix_trace.continuousAt.tendsto.comp hpt).eventually (gt_mem_nhds hz)
  have hA:=hd (P := A) (rank_normal_continuous hτ hb G hH e) hn
  have hB:=hd (P := B) (free_normal_continuous hτ G hH f) hc
  have he : ∀ᶠ t in 𝓝[>]0, (X t).PosDef ∧ ((A (X t))*V t).trace<0 ∧ ((B (X t))*V t).trace<0 :=
    (hW.and (hA.and hB)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ t : ℝ in 𝓝[>]0, 0<t:=self_mem_nhdsWithin
  obtain ⟨t,ht,hy,hn',hc'⟩:=(hp.and he).exists
  change 0<t at ht
  have step (P : Matrix ι ι ℝ) : (P*(X t)).trace=(P*H).trace+t*(P*(V t)).trace := by
    dsimp only [X];rw [Matrix.mul_add,trace_add,Matrix.mul_smul,trace_smul,smul_eq_mul]
  have h₁:=rank_affine_support a hτ hb hG hy e H hH b hb
  have h₂:=(free_affine_support a hτ hG hy hf).2 H hH
  change _+((A (X t)*H).trace-(A (X t)*X t).trace)+_*(b-b)≤_ at h₁
  change _+((B (X t)*H).trace-(B (X t)*X t).trace)≤_ at h₂
  rw [step,sub_self,mul_zero,add_zero] at h₁
  rw [step] at h₂
  exact ⟨X t,hy,by linarith only [h₁,mul_neg_of_pos_of_neg ht hn'],by linarith only [h₂,mul_neg_of_pos_of_neg ht hc']⟩

end
end ConfidenceBalls.Contact
