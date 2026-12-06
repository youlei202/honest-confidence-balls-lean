module

public import ConfidenceBalls.ContactGaussianOptimizer

/-! Explicit support normals and minimizing lengths for the rank-one and
free-column Gaussian diagnostic rates. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

def signal (G H : Matrix ι ι ℝ) (e : ι→ℝ) := Gram.loss H (G⁻¹*ᵥe)

def rankRoot (τ b : ℝ) (G H : Matrix ι ι ℝ) (e : ι→ℝ) := positiveRoot τ b (signal G H e)

def freeRoot (τ : ℝ) (G H : Matrix ι ι ℝ) (e : ι→ℝ) := max τ (signal G H e/Gram.loss G⁻¹ e)

def freeLength (τ : ℝ) (G H : Matrix ι ι ℝ) (e : ι→ℝ) :=
  max 0 ((signal G H e-τ*Gram.loss G⁻¹ e)/(Gram.loss G⁻¹ e)^2)

def normalAt (τ b k : ℝ) (G H : Matrix ι ι ℝ) (e : ι→ℝ) :=
  dualNormal G (dualPrecision τ b k H (G⁻¹*ᵥe))

def lengthNormal (k : ℝ) (G H : Matrix ι ι ℝ) (e : ι→ℝ) :=
  (Gram.loss G⁻¹ e-signal G H e/k)/2

theorem freeRoot_spec {τ : ℝ} (hτ : 0<τ) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {e : ι→ℝ} (he : e≠0) :
    let k:=freeRoot τ G H e
    let b:=freeLength τ G H e
    0<k ∧ 0≤b ∧ k^2=τ*k+b*signal G H e ∧ 0≤lengthNormal k G H e ∧ b*lengthNormal k G H e=0 := by
  let t:=signal G H e
  let g:=Gram.loss G⁻¹ e
  have hg : 0<g := Gram.loss_pos hG.inv he
  have ht : 0≤t := Gram.loss_nonneg hH.posSemidef _
  change let k:=max τ (t/g); let b:=max 0 ((t-τ*g)/g^2); 0<k ∧ 0≤b ∧ k^2=τ*k+b*t ∧ 0≤(g-t/k)/2 ∧ b*((g-t/k)/2)=0
  dsimp only
  by_cases hh : t≤τ*g
  · rw [max_eq_left ((div_le_iff₀ hg).mpr hh),max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))]
    have h' : t/τ≤g := (div_le_iff₀ hτ).mpr (by linarith)
    exact ⟨hτ,le_rfl,by ring,by linarith,by ring⟩
  · have hs : τ*g<t := lt_of_not_ge hh
    have hp : 0<t := (mul_pos hτ hg).trans hs
    rw [max_eq_right ((le_div_iff₀ hg).mpr hs.le),max_eq_right (div_nonneg (by linarith) (sq_nonneg _))]
    have hi : t/(t/g)=g := by field_simp
    rw [hi,sub_self,zero_div,mul_zero]
    exact ⟨div_pos hp hg,div_nonneg (by linarith) (sq_nonneg _),by field_simp;ring,le_rfl,rfl⟩

theorem rank_affine_support (a : η) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) {G H : Matrix ι ι ℝ}
    (hG : G.PosDef) (hH : H.PosDef) (e : ι→ℝ) :
    let k:=rankRoot τ b G H e
    let A:=normalAt τ b k G H e
    let β:=lengthNormal k G H e
    ∀ H' : Matrix ι ι ℝ, H'.PosDef → ∀ b'≥0, rankRate η τ G e b H+
    ((A*H').trace-(A*H).trace)+β*(b'-b)≤rankRate η τ G e b' H' := by
  have ⟨hk,he⟩:=positiveRoot_spec hτ hb (Gram.loss_nonneg hH.posSemidef (G⁻¹*ᵥe))
  obtain ⟨h₁,h₂,h₃⟩:=rank_support_at a hG hH hτ hb hk e he
  let k:=rankRoot τ b G H e
  let A:=normalAt τ b k G H e
  let T:=(dualPrecision τ b k H (G⁻¹*ᵥe))⁻¹
  change rankRate η τ G e b H=(A*H).trace-(τ*centralCoeff G T+b*biasCoeff G T e) at h₁
  change biasCoeff G T e=(signal G H e/k-Gram.loss G⁻¹ e)/2 at h₂
  dsimp only
  intro H' hh b' hb'
  have hu:=h₃ H' hh b' hb'
  change (A*H').trace-(τ*centralCoeff G T+b'*biasCoeff G T e)≤_ at hu
  change _+((A*H').trace-(A*H).trace)+lengthNormal k G H e*(b'-b)≤_
  rw [h₁,h₂]
  rw [h₂] at hu
  unfold lengthNormal
  linarith only [hu]

theorem free_affine_support (a : η) {τ : ℝ} (hτ : 0<τ) {G H : Matrix ι ι ℝ}
    (hG : G.PosDef) (hH : H.PosDef) {e : ι→ℝ} (he : e≠0) :
    let k:=freeRoot τ G H e
    let b:=freeLength τ G H e
    let A:=normalAt τ b k G H e
    freeRate η τ G e H=rankRate η τ G e b H ∧
    ∀ H' : Matrix ι ι ℝ, H'.PosDef → freeRate η τ G e H+((A*H').trace-(A*H).trace)≤freeRate η τ G e H' := by
  let k:=freeRoot τ G H e
  let b:=freeLength τ G H e
  let A:=normalAt τ b k G H e
  let T:=(dualPrecision τ b k H (G⁻¹*ᵥe))⁻¹
  obtain ⟨hk,hb,hE,hs,hb0⟩:=freeRoot_spec hτ hG hH he
  obtain ⟨eqn,coeff,_⟩:=rank_support_at a hG hH hτ hb hk e hE
  change rankRate η τ G e b H=(A*H).trace-(τ*centralCoeff G T+b*biasCoeff G T e) at eqn
  change biasCoeff G T e=(signal G H e/k-Gram.loss G⁻¹ e)/2 at coeff
  have hc : biasCoeff G T e= -lengthNormal k G H e := by rw [coeff,lengthNormal];ring
  have hW:=dual_precision_pos hτ hb hk hH (G⁻¹*ᵥe)
  have heA : G⁻¹-(2*(1:ℝ)) • A=dualPrecision τ b k H (G⁻¹*ᵥe) := dualNormal_domain G _
  have hP : (G⁻¹-(2*(1:ℝ)) • A).PosDef:=heA.symm ▸ hW
  have hT : tiltedCov G A 1=T:=congrArg (fun Z : Matrix ι ι ℝ=>Z⁻¹) heA
  have lo (H' : Matrix ι ι ℝ) (hh : H'.PosDef) :
      (A*H').trace-τ*centralCoeff G T≤freeRate η τ G e H' := by
    apply le_csInf
    · obtain ⟨z,hz⟩:=admissible_factor (G := G) (τ := τ) a hh (b := 0) le_rfl e
      exact ⟨z,0,le_rfl,hz⟩
    · rintro z ⟨b',hb',hz⟩
      have hh:=cumulant_le_on_factor hG hP hτ e hz
      dsimp only at hh
      rw [hT,one_mul,hc] at hh
      change 0≤lengthNormal k G H e at hs
      nlinarith only [hh,mul_nonneg hb' hs]
  have hi : freeRate η τ G e H≤rankRate η τ G e b H := by
    apply le_csInf (show {z : ℝ | orbitAccept η G τ z H (spike b e)}.Nonempty from admissible_factor a hH hb e)
    intro z hz
    exact csInf_le ⟨0,fun _ ⟨_,_,hv⟩=>accepted_nonneg hτ hG hv⟩ ⟨b,hb,hz⟩
  change b*lengthNormal k G H e=0 at hb0
  rw [hc,mul_neg,hb0,neg_zero,add_zero] at eqn
  have heq:=le_antisymm hi (eqn ▸ lo H hH)
  exact ⟨heq,fun H' hh=>by change _+((A*H').trace-(A*H).trace)≤_;rw [heq,eqn];linarith only [lo H' hh]⟩

end
end ConfidenceBalls.Contact
