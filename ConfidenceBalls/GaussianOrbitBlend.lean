module

public import ConfidenceBalls.GaussianOrbitStrictLower
public import ConfidenceBalls.GaussianFaceBlendLoss

/-! Interpolate toward the typical point of the specified orbit. Adding
the same nominal mean on fresh factor rows preserves its Gram and costs
no additional displacement. The unrestricted joint face sees only the
trusted coordinate. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

def freeRows (M : Matrix η ι ℝ) : Matrix η (Option ι) ℝ := fun r j=>j.elim 0 (M r)
def freeGram (M : Matrix η ι ℝ) := (freeRows M)ᵀ*freeRows M

omit [Fintype ι] [DecidableEq ι] [DecidableEq η] in
theorem diag_freeGram (M : Matrix η ι ℝ) : diag (freeGram M)=Mᵀ*M := rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq η] in
theorem free_at_anchor (M : Matrix η ι ℝ) : freeGram M none none=0 := by
  simp [freeGram,freeRows,Matrix.mul_apply]

omit [DecidableEq η] in
theorem add_free_to_face {G S : Full ι} {a e : ℝ} (he : 0≤e) (M : Matrix η ι ℝ)
    (hj : strictFace (fun _:Unit=>(none : Option ι)) G a S) :
    strictFace (fun _:Unit=>(none : Option ι)) G a (S+e•freeGram M) := by
  obtain ⟨T,ht,hs,hc⟩:=hj
  have hS : S+e•freeGram M-T=(S-T)+e•freeGram M := by abel
  refine ⟨T,ht,hS ▸ hs.add ((Studies.diagnostic_gram_psd (freeRows M)).smul he),?_⟩
  let f : Unit→Option ι:=fun _=>none
  have zero_anch : (S+e•freeGram M-T).submatrix f f=(S-T).submatrix f f := by
    ext i j;change S none none+e*freeGram M none none-T none none=S none none-T none none
    rw [free_at_anchor];ring
  change divergence G T+((G.submatrix f f)⁻¹*(S+e•freeGram M-T).submatrix f f).trace/2<a
  rwa [zero_anch]

theorem schur_mono {S T : Full ι} (hs : S.PosDef) (ht : T.PosDef) (hinc : (T-S).PosSemidef) :
    Fiber.value (diag S) (pt S)≤Fiber.value (diag T) (pt T) := by
  let w:=Fiber.center (diag T) (pt T)
  have hsD : (diag S).PosDef:=hs.submatrix (Option.some_injective ι)
  have htD : (diag T).PosDef:=ht.submatrix (Option.some_injective ι)
  have hlo:=Fiber.lower hsD (pt S) w
  have hup:=Fiber.attains htD (pt T)
  change Fiber.loss (diag T) (pt T) w=_ at hup
  rw [fiber_loss hs.isHermitian.isSymm] at hlo
  rw [fiber_loss ht.isHermitian.isSymm] at hup
  have hnn:=Gram.loss_nonneg hinc (weights w)
  rw [Gram.loss,Matrix.sub_mulVec,dotProduct_sub] at hnn
  exact hlo.trans ((sub_nonneg.mp hnn).trans_eq hup)

omit [DecidableEq η] in
theorem free_blend_lower {G S : Full ι} (hG : G.PosDef) (hS : S.PosDef) (M : Matrix η ι ℝ)
    {τ t e : ℝ} (ht : 0<t) (htv : t*τ≤1) (he : 0≤e) :
    t*Fiber.value (diag S) (pt S)≤
      Fiber.value (diag (blend G S τ t+e•freeGram M)) (pt (blend G S τ t+e•freeGram M)) := by
  have htS : (blend G S τ t).PosDef :=
    (hS.smul ht).add_posSemidef (hG.posSemidef.smul (sub_nonneg.mpr htv))
  have hp := (Studies.diagnostic_gram_psd (freeRows M)).smul he
  have hinc : (blend G S τ t+e•freeGram M-blend G S τ t).PosSemidef := by
    rw [add_sub_cancel_left];exact hp
  apply LE.le.trans _ (schur_mono htS (htS.add_posSemidef hp) hinc)
  have hsD : (diag S).PosDef:=hS.submatrix (Option.some_injective ι)
  have hh:=blended_value hG hsD (fun _:Unit=>S) (fun _=>1)
    (by simp) ht htv
  simpa only [Fintype.sum_unique,one_smul,diag_blend] using hh

def mixRows (t e : ℝ) (Y M : Matrix η ι ℝ) : Matrix (η ⊕ η) ι ℝ :=
  OrbitPadding.stack (√t•Y) (√e•M)

omit [Fintype ι] [DecidableEq ι] [DecidableEq η] in
theorem mix_gram {t e : ℝ} (ht : 0≤t) (he : 0≤e) (Y M : Matrix η ι ℝ) :
    (mixRows t e Y M)ᵀ*mixRows t e Y M=t•(Yᵀ*Y)+e•(Mᵀ*M) := by
  have hh : (mixRows t e Y M)ᵀ*mixRows t e Y M=(√t•Y)ᵀ*(√t•Y)+(√e•M)ᵀ*(√e•M) :=
    OrbitPadding.stack_gram _ _
  rw [hh]
  simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,sq_sqrt ht,sq_sqrt he]

theorem mix_trace {t e : ℝ} (ht : 0≤t) (G : Matrix ι ι ℝ) (Y M : Matrix η ι ℝ) :
    factorTrace G (mixRows t e Y M-mixRows t e M M) 1=t*factorTrace G (Y-M) 1 := by
  let D:=Y-M
  let Z:=mixRows t e Y M-mixRows t e M M
  have he : Z=mixRows t 0 D (0 : Matrix η ι ℝ) := by
    ext i j;cases i with
    | inl i=>change √t*Y i j-√t*M i j=√t*(Y i j-M i j);ring
    | inr i=>change √e*M i j-√e*M i j=√0*0;ring
  have hgram : Zᵀ*Z=t•(Dᵀ*D) := by rw [he,mix_gram ht le_rfl,zero_smul,add_zero]
  change ((Z*G⁻¹*Zᵀ)*1).trace=t*(((D*G⁻¹)*Dᵀ)*1).trace
  rw [Matrix.mul_one,Matrix.mul_one,Matrix.trace_mul_comm (Z*G⁻¹),Matrix.trace_mul_comm (D*G⁻¹),
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hgram,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]

end
end ConfidenceBalls.MultiFace
