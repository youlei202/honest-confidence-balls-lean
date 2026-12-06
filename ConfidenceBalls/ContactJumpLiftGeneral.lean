module

public import ConfidenceBalls.ContactJumpContinuity
public import ConfidenceBalls.GaussianLabelRegimes

/-! A continuous choice of full Gram on each reliable face at a
prescribed diagnostic, obtained by conditional Gaussian extension. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Matrix Set Real Filter MultiGaussian MultiFace TraceGaussian
open scoped Matrix Topology

noncomputable section

variable {ι κ κ' η : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype η]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq κ'] [DecidableEq η]

def witnessMean (D H : Matrix κ κ ℝ) (v b : ℝ) (e : κ→ℝ) :=
  (rankRoot v b D H e)⁻¹ • (H*ᵥ(D⁻¹*ᵥe))

def witnessGram (G : Matrix ι ι ℝ) (P : Matrix κ ι ℝ) (v : ℝ) (H : Matrix κ κ ℝ) (b : ℝ) (e : κ→ℝ) (m : ι→ℝ) :=
  let D:=P*G*Pᵀ
  let q:=witnessMean D H v b e
  let R:=extendWeight G P
  let u:=R*ᵥ(q-e)+m
  spike b u+centralExtension G P v (H-spike b q)

theorem witness_attained (a : η) {G : Matrix ι ι ℝ} (hG : G.PosDef) (P : Matrix κ ι ℝ)
    (hD : (P*G*Pᵀ).PosDef) {H : Matrix κ κ ℝ} (hH : H.PosDef)
    {v b : ℝ} (hv : 0<v) (hb : 0≤b) (e : κ→ℝ) (m : ι→ℝ) (hm : P*ᵥm=e) :
    let S:=witnessGram G P v H b e m
    P*S*Pᵀ=H ∧ orbitAccept Unit G v (rankRate η v (P*G*Pᵀ) e b H) S (spike b m) := by
  let D:=P*G*Pᵀ
  let R:=extendWeight G P
  let q:=witnessMean D H v b e
  let u:=R*ᵥ(q-e)+m
  let T:=(dualPrecision v b (rankRoot v b D H e) H (D⁻¹*ᵥe))⁻¹
  obtain ⟨hT,hcov,hcost⟩:=rank_realized_explicit a hD hH hv hb e
  change H=spike b q+v • T at hcov
  change v*divergence D T+b*Gram.loss D⁻¹ (q-e)/2=rankRate η v D e b H at hcost
  have ht : H-spike b q=v • T := by rw [hcov];abel
  let U:=centralExtension G P v (v • T)
  obtain ⟨hp,hdiag,hc⟩:=extend_covariance_explicit hG P hD (hT.smul hv) hv
  change U.PosDef at hp
  change P*U*Pᵀ=v • T at hdiag
  change wishartCost v G U ≤ wishartCost v D (v • T) at hc
  rw [cost_scale hT hv] at hc
  have hr : P*ᵥu=q := by
    change P*ᵥ(R*ᵥ(q-e)+m)=q
    rw [mulVec_add,mulVec_mulVec,extended_identity P hD,one_mulVec,hm,sub_add_cancel]
  have proj : P*spike b u*Pᵀ=spike b q := by
    rw [spike,Matrix.mul_smul,Matrix.smul_mul,mul_vecMulVec,vecMulVec_mul,←mulVec_transpose,transpose_transpose,hr]
    rfl
  change P*(spike b u+centralExtension G P v (H-spike b q))*Pᵀ=H ∧ _
  rw [ht]
  constructor
  · rw [Matrix.mul_add,Matrix.add_mul,proj,hdiag,hcov]
  · change orbitAccept Unit G v (rankRate η v D e b H) (spike b u+centralExtension G P v (H-spike b q)) (spike b m)
    rw [ht]
    refine ⟨U,factorAt () b u,factorAt () b m,hp,by rw [factorAt_gram () hb],factorAt_gram () hb m,?_⟩
    rw [factorAt_diff () hb,show u-m=R*ᵥ(q-e) from add_sub_cancel_right ..,extended_mahalanobis hG P hD,←hcost]
    linarith only [hc]

theorem witness_face (a : η) {G : Matrix ι ι ℝ} (hG : G.PosDef) (P : Matrix κ ι ℝ)
    (hD : (P*G*Pᵀ).PosDef) {H : Matrix κ κ ℝ} (hH : H.PosDef)
    {v b : ℝ} (hv : 0<v) (hb : 0≤b) (e : κ→ℝ) (m : ι→ℝ) (hm : P*ᵥm=e)
    (g : κ'→ι) (hg : Function.Injective g) (hclean : ∀j,m (g j)=0) :
    let S:=witnessGram G P v H b e m
    P*S*Pᵀ=H ∧ jointAccept g G v (rankRate η v (P*G*Pᵀ) e b H) S := by
  obtain ⟨hd,h⟩:=witness_attained a hG P hD hH hv hb e m hm
  exact ⟨hd,joint_of_orbit hG g hg (fun j=>by simp [spike,vecMulVec_apply,hclean]) h⟩

private theorem matrix_product {X α β γ : Type*} [TopologicalSpace X] [Fintype β] {x : X}
    {g : X→Matrix α β ℝ} {h : X→Matrix β γ ℝ} (gc : ContinuousAt g x) (hc : ContinuousAt h x) :
    ContinuousAt (fun y=>g y*h y) x := (show Continuous (fun z : Matrix α β ℝ×Matrix β γ ℝ=>z.1*z.2) by fun_prop).continuousAt.comp (gc.prodMk hc)

private theorem applied_matrix {X α β : Type*} [TopologicalSpace X] [Fintype β] {x : X}
    {g : X→Matrix α β ℝ} {h : X→β→ℝ} (gc : ContinuousAt g x) (hc : ContinuousAt h x) :
    ContinuousAt (fun y=>g y*ᵥh y) x := (show Continuous (fun z : Matrix α β ℝ×(β→ℝ)=>z.1*ᵥz.2) by fun_prop).continuousAt.comp (gc.prodMk hc)

private theorem continuous_spike {X α : Type*} [TopologicalSpace X] {x : X}
    {w : X→α→ℝ} {b : X→ℝ} (bc : ContinuousAt b x) (h : ContinuousAt w x) : ContinuousAt (fun y=>spike (b y) (w y)) x :=
    bc.smul ((show Continuous (fun z : α→ℝ=>vecMulVec z z) by unfold Matrix.vecMulVec;fun_prop).continuousAt.comp h)

theorem witnessGram_continuous {X : Type*} [TopologicalSpace X] {x : X} {G : X→Matrix ι ι ℝ} {H : X→Matrix κ κ ℝ}
    {v b : X→ℝ} (gc : ContinuousAt G x) (hc : ContinuousAt H x) (vc : ContinuousAt v x) (bc : ContinuousAt b x)
    (P : Matrix κ ι ℝ) (hp : (P*G x*Pᵀ).PosDef) (hH : (H x).PosDef) (v₀ : 0<v x) (b₀ : 0≤b x) (e : κ→ℝ) (m : ι→ℝ) :
    ContinuousAt (fun y=>witnessGram (G y) P (v y) (H y) (b y) e m) x := by
  let D (y : X):=P*G y*Pᵀ
  let p (y : X):=(D y)⁻¹*ᵥe
  let k (y : X):=rankRoot (v y) (b y) (D y) (H y) e
  let q (y : X):=witnessMean (D y) (H y) (v y) (b y) e
  let R (y : X):=extendWeight (G y) P
  let E (y : X):=extendNoise (G y) P
  let u (y : X):=R y*ᵥ(q y-e)+m
  have dc : ContinuousAt D x := matrix_product (matrix_product continuousAt_const gc) continuousAt_const
  have di : ContinuousAt (fun y=>(D y)⁻¹) x := (continuousAt_matrix_inv (D x) (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hp.det_pos.ne')).comp dc
  have pc : ContinuousAt p x := (show Continuous (fun U : Matrix κ κ ℝ=>U*ᵥe) by fun_prop).continuousAt.comp di
  have ec : ContinuousAt (fun y=>Gram.loss (H y) (p y)) x :=
    (show Continuous (fun w : Matrix κ κ ℝ×(κ→ℝ)=>Gram.loss w.1 w.2) by unfold Gram.loss Matrix.mulVec dotProduct;fun_prop).continuousAt.comp (hc.prodMk pc)
  have kc : ContinuousAt k x := by
    change ContinuousAt (fun y=>(v y+√(v y^2+4*b y*Gram.loss (H y) (p y)))/2) x
    fun_prop
  have kn : k x≠0 := (positiveRoot_spec v₀ b₀ (Gram.loss_nonneg hH.posSemidef (p x))).1.ne'
  have qc : ContinuousAt q x := (kc.inv₀ kn).smul (applied_matrix hc pc)
  have rc : ContinuousAt R x := matrix_product (matrix_product gc continuousAt_const) di
  have en : ContinuousAt E x := continuousAt_const.sub (matrix_product rc continuousAt_const)
  have uc : ContinuousAt u x := (applied_matrix rc (qc.sub continuousAt_const)).add continuousAt_const
  have et : ContinuousAt (fun y=>(E y)ᵀ) x := (show Continuous (fun M : Matrix ι ι ℝ=>Mᵀ) by fun_prop).continuousAt.comp en
  have rt : ContinuousAt (fun y=>(R y)ᵀ) x := (show Continuous (fun M : Matrix ι κ ℝ=>Mᵀ) by fun_prop).continuousAt.comp rc
  exact (continuous_spike bc uc).add ((vc.smul (matrix_product (matrix_product en gc) et)).add (matrix_product (matrix_product rc (hc.sub (continuous_spike bc qc))) rt))

end
end ConfidenceBalls.Contact
