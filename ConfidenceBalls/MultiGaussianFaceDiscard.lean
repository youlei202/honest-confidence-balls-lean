module

public import ConfidenceBalls.MultiGaussianFaceSimulation

/-! Exact reduction from the full study experiment to any retained subset.
Discarded means are chosen by Gaussian regression, which is permitted on
every reduced coverage face. Both confidence constraints retain their
original finite-sample error budget. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq κ] [DecidableEq σ]

def pick (f : κ→ι) : Matrix κ ι ℝ := fun i j=>if f i=j then 1 else 0

omit [Fintype κ] [DecidableEq κ] in
theorem pick_action (f : κ→ι) (x : ι→ℝ) (i : κ) : (pick f*ᵥx) i=x (f i) := by
  simp [pick,Matrix.mulVec,dotProduct]

omit [Fintype κ] [DecidableEq κ] in
theorem pick_cov (f : κ→ι) (G : Matrix ι ι ℝ) : pick f*G*(pick f)ᵀ=G.submatrix f f := by
  ext i j;simp [pick,Matrix.mul_apply]

def regress (G : Full ι) (I : Finset ι) := G*(pick (incl I))ᵀ*(design G I)⁻¹
def residual (G : Full ι) (I : Finset ι) := (1 : Full ι)-regress G I*pick (incl I)

theorem regress_id {G : Full ι} (hG : G.PosDef) (I : Finset ι) :
    pick (incl I)*regress G I=1 := by
  let H:=design G I
  have hp : H.PosDef := hG.submatrix (incl_injective I)
  rw [regress,← Matrix.mul_assoc,← Matrix.mul_assoc,pick_cov]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne')

theorem regress_restrict {G : Full ι} (hG : G.PosDef) (I : Finset ι) (x : Option I→ℝ) (j : Option I) :
    (regress G I*ᵥx) (incl I j)=x j := by
  rw [← pick_action (incl I) (regress G I*ᵥx) j,Matrix.mulVec_mulVec,regress_id hG,Matrix.one_mulVec]

theorem regress_covariance {G : Full ι} (hG : G.PosDef) (I : Finset ι) :
    regress G I*design G I*(regress G I)ᵀ+residual G I*G*(residual G I)ᵀ=G := by
  let P:=pick (incl I)
  let W:=regress G I
  let H:=design G I
  let D:=residual G I
  have hH : H.PosDef := hG.submatrix (incl_injective I)
  have he : P*G*Pᵀ=H := pick_cov _ _
  have wh : W*H=G*Pᵀ := by
    change (G*Pᵀ*H⁻¹)*H=_
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),Matrix.mul_one]
  have hw : H*Wᵀ=P*G := by
    simpa only [transpose_mul,transpose_transpose,hH.isHermitian.isSymm.eq,hG.isHermitian.isSymm.eq]
      using congrArg Matrix.transpose wh
  have dg : D*G=G-W*(P*G) := by change (1-W*P)*G=_;rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  have dz : D*G*Pᵀ=0 := by rw [dg,Matrix.sub_mul,Matrix.mul_assoc,he,wh,sub_self]
  have dd : D*G*Dᵀ=D*G := by
    change D*G*(1-W*P)ᵀ=_
    rw [transpose_sub,transpose_one,transpose_mul,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,dz,Matrix.zero_mul,sub_zero]
  change W*H*Wᵀ+(D*G)*Dᵀ=G
  rw [dd,dg,Matrix.mul_assoc,hw]
  abel

def extend (G : Full ι) (I : Finset ι) (s : State σ I) : State σ ι :=
  (s.1,fun r j=>(regress G I*ᵥmean s.1 s.2 r) (some j))

omit [DecidableEq σ] in
theorem extend_mean {G : Full ι} (hG : G.PosDef) (I : Finset ι) (s : State σ I) :
    mean (extend G I s).1 (extend G I s).2=color (regress G I) (mean s.1 s.2) := by
  funext r j;cases j with
  | none=> exact (regress_restrict hG I (mean s.1 s.2 r) none).symm
  | some _=>rfl

omit [DecidableEq σ] in
theorem extend_nominal {G : Full ι} (hG : G.PosDef) (I J : Finset ι) (hJI : J⊆I)
    (s : State σ I) (hs : s∈nominal (localFace I J)) : extend G I s∈nominal J := by
  intro r j hj
  let j' : I:=⟨j,hJI hj⟩
  have hv : j'∈localFace I J := by simp [localFace,j',hj]
  exact (regress_restrict hG I (mean s.1 s.2 r) (some j')).trans (hs r j' hv)

omit [DecidableEq σ] in
theorem extend_coverage {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (I : Finset ι)
    (s : State σ I) (hs : s∈coverage (localFaces F I)) : extend G I s∈coverage F := by
  obtain ⟨A,hA,hS⟩:=hs
  refine ⟨A.image Subtype.val,by simpa [localFaces] using hA,?_⟩
  intro r j hj
  obtain ⟨j',hmem,hval⟩:=Finset.mem_image.mp hj
  subst j
  exact (regress_restrict hG I (mean s.1 s.2 r) (some j')).trans (hS r j' hmem)

def restore (G : Full ι) (I : Finset ι) : Kernel (Data σ I) (Data σ ι) :=
  Kernel.deterministic (fun z : Data σ I × Data σ ι=>color (regress G I) z.1+color (residual G I) z.2)
      (by have hw:=measurable_color (σ := σ) (regress G I);have hz:=measurable_color (σ := σ) (residual G I);fun_prop) ∘ₖ
    (Kernel.id ×ₖ Kernel.const (Data σ I) (observed G (0:Data σ ι)))

instance (G : Full ι) (I : Finset ι) : IsMarkovKernel (restore (σ := σ) G I) := by
  unfold restore;infer_instance

omit [DecidableEq σ] in
theorem restore_model {G : Full ι} (hG : G.PosDef) (I : Finset ι) (s : State σ I) :
    restore G I ∘ₘ model (design G I) s=model G (extend G I s) := by
  rw [restore,← Measure.comp_assoc,Measure.deterministic_comp_eq_map,← Measure.compProd_eq_comp_prod,Measure.compProd_const]
  have hp : (design G I).PosSemidef := (hG.submatrix (incl_injective I)).posSemidef
  have hm:=mixed_rows hp hG.posSemidef (regress G I) (residual G I) (mean s.1 s.2)
  rw [regress_covariance hG,← extend_mean hG] at hm
  exact hm.map_eq

omit [DecidableEq σ] in
/-- Compose *any* full randomized rule with the parameter-independent
simulator. Only the free discarded means are specialized. -/
theorem discard_rule {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (I J : Finset ι) (hJI : J⊆I)
    (K : Experiment.Rule (Data σ ι) (E σ)) [IsMarkovKernel K] (r δ : ℝ≥0∞)
    (hc : Experiment.valid (model G) Prod.fst K (coverage F) ⊤ δ)
    (hw : Experiment.valid (model G) Prod.fst K (nominal J) r δ) :
    IsMarkovKernel (K ∘ₖ restore G I) ∧
    Experiment.valid (model (design G I)) Prod.fst (K ∘ₖ restore G I) (coverage (localFaces F I)) ⊤ δ ∧
    Experiment.valid (model (design G I)) Prod.fst (K ∘ₖ restore G I) (nominal (localFace I J)) r δ := by
  refine ⟨inferInstance,?_,?_⟩
  · intro s hs
    rw [← Measure.comp_assoc,restore_model hG]
    exact hc (extend G I s) (extend_coverage hG F I s hs)
  · intro s hs
    rw [← Measure.comp_assoc,restore_model hG]
    exact hw (extend G I s) (extend_nominal hG I J hJI s hs)

omit [DecidableEq σ] in
theorem discard_feasible {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (I J : Finset ι)
    (hJI : J⊆I) {r δ : ℝ≥0∞} (h : Experiment.feasible (model (σ := σ) G) Prod.fst (coverage F) (nominal J) r δ) :
    Experiment.feasible (model (design G I)) Prod.fst (coverage (localFaces F I)) (nominal (σ := σ) (localFace I J)) r δ := by
  obtain ⟨K,hK,hc,hw⟩:=h
  let _:=hK
  exact ⟨K ∘ₖ restore G I,discard_rule hG F I J hJI K r δ hc hw⟩

omit [DecidableEq σ] in
theorem discard_radius {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (I J : Finset ι)
    (hJI : J⊆I) (δ : ℝ≥0∞) :
    Experiment.radius (model (design G I)) Prod.fst (coverage (localFaces F I)) (nominal (σ := σ) (localFace I J)) δ ≤
      Experiment.radius (model (σ := σ) G) Prod.fst (coverage F) (nominal J) δ :=
  sInf_le_sInf (fun _ h=>discard_feasible hG F I J hJI h)

end
end ConfidenceBalls.MultiFace
