module

public import ConfidenceBalls.ContactGaussianDescent

/-! At a positive boundary with no strict overlap the real Gaussian
factor rates supply the contact certificate, including a positive length
slope and two opposite, nonzero normals. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

private theorem opposite_forms {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (p q : E→ₗ[ℝ]ℝ) (hp : ∃x∈V,p x<0) (hq : ∃x∈V,q x<0)
    (h : ∀x∈V,p x<0→0≤q x) :
    ∃ r>0, ∀ x∈V,q x= -r*p x := by
  obtain ⟨x,hx,hpx⟩:=hp
  let v:= (-(p x)⁻¹) • x
  have hv : v∈V:=V.smul_mem _ hx
  have hpv : p v= -1 := by dsimp [v];simp [hpx.ne]
  have hqv : 0≤q v:=h v hv (by linarith)
  have hz (w : E) (hw : w∈V) (hpw : p w=0) : q w=0 := by
    by_contra hn
    let t:=(-1-q v)/q w
    have hh:=h (v+t • w) (V.add_mem hv (V.smul_mem _ hw)) (by simp [hpw,hpv])
    rw [map_add,q.map_smul t w,smul_eq_mul,show t*q w= -1-q v from div_mul_cancel₀ _ hn] at hh
    linarith
  have eqn (y : E) (hy : y∈V) : q y= -(q v)*p y := by
    have hh:=hz (y+(p y) • v) (V.add_mem hy (V.smul_mem _ hv)) (by simp [hpv])
    rw [map_add,map_smul,smul_eq_mul] at hh;linarith
  obtain ⟨y,hy,hqy⟩:=hq
  have hp' : 0<q v := lt_of_le_of_ne hqv (fun he=>by rw [eqn y hy,← he] at hqy;linarith)
  exact ⟨_,hp',eqn⟩

omit [Fintype ι] [DecidableEq ι] in
def symmetricSpace : Submodule ℝ (Matrix ι ι ℝ) where
  carrier:={H | H.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' := fun hx hy=>Matrix.IsSymm.add hx hy
  smul_mem' := fun r _ hx=>Matrix.IsSymm.smul hx r

omit [DecidableEq ι] in
def traceForm (A : Matrix ι ι ℝ) : Matrix ι ι ℝ→ₗ[ℝ]ℝ where
  toFun H:=(A*H).trace
  map_add' X Y:=by rw [Matrix.mul_add,trace_add]
  map_smul' t X:=by simp [trace_smul]

theorem typical_rank (a : η) {G : Matrix ι ι ℝ} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (e : ι→ℝ) :
    rankRate η τ G e b (tiltedDiagnostic τ b G e)≤0 := by
  have hh:=(tiltedDiagnostic_cost a hτ hb hG hG e e).1
  simpa [Gram.loss,divergence_self hG] using hh

/-- This input describes primal sublevels only. Opposing gradients, bias
derivatives and cumulants are conclusions. -/
theorem certificate_at_boundary (a : η) {G H : Matrix ι ι ℝ} {e f : ι→ℝ} {τ b : ℝ}
    (hτ : 0<τ) (hb : 0<b) (hG : G.PosDef) (hH : H.PosDef) (hf : f≠0)
    (hn : rankRate η τ G e b H=1) (hc : freeRate η τ G f H=1)
    (hcontact : ∀ X : Matrix ι ι ℝ, X.PosDef → rankRate η τ G e b X<1 → 1≤freeRate η τ G f X) :
    ∃ c : SupportingContact {X : Matrix ι ι ℝ | X.PosDef}
      (fun z=>rankRate η τ G e z.2 z.1) (freeRate η τ G f), c.point=H ∧ c.bias=b := by
  let k:=rankRoot τ b G H e
  let A:=normalAt τ b k G H e
  let B:=normalAt τ (freeLength τ G H f) (freeRoot τ G H f) G H f
  let β:=lengthNormal k G H e
  let p:=traceForm A
  let q:=traceForm B
  have ns (X : Matrix ι ι ℝ) (hx : X.PosDef) (z : ℝ) (hz : 0≤z) :
      1+(p X-p H)+β*(z-b)≤rankRate η τ G e z X := by
    have hh:=rank_affine_support a hτ hb.le hG hH e X hx z hz
    rwa [hn] at hh
  have cs (X : Matrix ι ι ℝ) (hx : X.PosDef) : 1+(q X-q H)≤freeRate η τ G f X := by
    have hh:=(free_affine_support a hτ hG hH hf).2 X hx
    rwa [hc] at hh
  have noDesc (D : Matrix ι ι ℝ) (hd : D.IsSymm) (ha : p D<0) : 0≤q D := by
    by_contra! hq
    obtain ⟨X,hx,hN,hC⟩:=diagnostic_descent a hτ hb.le hG hH hf hd ha hq
    rw [hn] at hN;rw [hc] at hC
    exact (hcontact X hx hN).not_gt hC
  let Z:=τ • G
  let V:=tiltedDiagnostic τ b G e
  have hZ : Z.PosDef:=hG.smul hτ
  have hV : V.PosDef:=tiltedDiagnostic_posDef hτ hb.le hG e
  have hnV:= (ns V hV b hb.le).trans (typical_rank a hG hτ hb.le e)
  have hcZ:= (cs Z hZ).trans (central_trial a hτ hG hG f).2
  rw [divergence_self hG,mul_zero] at hcZ
  let S:=symmetricSpace (ι := ι)
  have hV' : V-H∈S:=hV.isHermitian.isSymm.sub hH.isHermitian.isSymm
  have hZ' : Z-H∈S:=hZ.isHermitian.isSymm.sub hH.isHermitian.isSymm
  obtain ⟨r,hr,opp⟩:=opposite_forms S p q ⟨V-H,hV',by rw [map_sub];linarith⟩
    ⟨Z-H,hZ',by rw [map_sub];linarith⟩ noDesc
  have comp (X : Matrix ι ι ℝ) (hx : X.PosDef) :
      1-r*(p X-p H)≤freeRate η τ G f X := by
    have hh:=opp (X-H) (hx.isHermitian.isSymm.sub hH.isHermitian.isSymm)
    rw [map_sub,map_sub] at hh
    linarith only [hh,cs X hx]
  have hnZ:= (ns Z hZ 0 le_rfl).trans (central_trial a hτ hG hG e).1
  rw [divergence_self hG,mul_zero] at hnZ
  have hcz:=comp Z hZ
  have hu:=(central_trial a hτ hG hG f).2
  change freeRate η τ G f Z≤_ at hu
  rw [divergence_self hG,mul_zero] at hu
  have hpZ : 0<p Z-p H := pos_of_mul_pos_right (show 0<r*(p Z-p H) by linarith) hr.le
  have hβ : 0<β := by
    by_contra! h
    linarith only [hnZ,hpZ,mul_nonneg_of_nonpos_of_nonpos h (show 0-b≤0 by linarith)]
  exact ⟨⟨H,hH,b,hb,p,r,hr,β,hβ,hn,hc,ns,comp⟩,rfl,rfl⟩

end
end ConfidenceBalls.Contact
