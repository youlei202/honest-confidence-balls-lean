module

public import ConfidenceBalls.GaussianLabelCompact
public import ConfidenceBalls.FiberCompactHull

/-! Compactness of the entire attainable loss graph for bounded exact
configurations, including when a reliability label disappears. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι]

def labelValueGraph (η : Type*) [Fintype η] (G : Full ι) (F : Finset (Finset ι)) (A : Finset ι) (τ b : ℝ) :
    Set (Matrix ι ι ℝ × ℝ) := {z | (∀i,z.1 i i≤b) ∧ ∃H,orbitAccept η (diag G) τ 1 H z.1 ∧
    (unionFiber G {A} τ H).Nonempty ∧ z.2∈Fiber.value H '' convexHull ℝ (unionFiber G F τ H)}

private theorem continuous_label_loss {x : Matrix ι ι ℝ × Fiber.Point ι} (hx : x.1.PosDef) :
    ContinuousAt (fun z : Matrix ι ι ℝ × Fiber.Point ι=>Fiber.value z.1 z.2) x := by
  have hi:=continuousAt_matrix_inv x.1 (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hx.det_pos.ne')
  have hf : Continuous (fun z : Matrix ι ι ℝ × (ι→ℝ)=>Gram.loss z.1 z.2) := by
    unfold Gram.loss Matrix.mulVec dotProduct;fun_prop
  exact continuous_snd.fst.continuousAt.sub (hf.continuousAt.comp
    ((hi.comp continuous_fst.continuousAt).prodMk continuous_snd.snd.continuousAt))

theorem compact_labelValueGraph {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (A : Finset ι)
    {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) : IsCompact (labelValueGraph η G F A τ b) := by
  let D:=diag G
  have hD : D.PosDef:=hG.submatrix (Option.some_injective ι)
  let q:=labelDiagBound η D τ b
  let anchor:=Radial.upperRadius τ 0 1*G none none
  let cap:=max anchor q
  let s:=labelNominalGraph η D τ b
  let k:={x : Matrix ι ι ℝ × Fiber.Point ι | x.2∈convexHull ℝ (fiber G F τ cap x.1)}
  let u:=Prod.fst '' {x : Matrix ι ι ℝ × Fiber.Point ι | x.2∈fiber G {A} τ cap x.1}
  let pairs:=((s ×ˢ k)∩{x | x.1.2=x.2.1})∩(fun x=>x.2.1) ⁻¹' u
  let mapLoss (x : (Matrix ι ι ℝ × Matrix ι ι ℝ) × (Matrix ι ι ℝ × Fiber.Point ι)):=(x.1.1,Fiber.value x.2.1 x.2.2)
  have hk : IsCompact k:=Fiber.compact_convex_graph (compact_graph G F hτ cap)
  have hu : IsCompact u:=(compact_graph G {A} hτ cap).image continuous_fst
  have hpair : IsCompact pairs:=(((compact_labelNominalGraph hD hτ hb).prod hk).inter_right
    (isClosed_eq (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_snd))).inter_right
      (hu.isClosed.preimage (continuous_fst.comp continuous_snd))
  have hqcap {B H : Matrix ι ι ℝ} (hh : (B,H)∈s) (j : ι) : H j j≤q := by
    obtain ⟨hbias,T,Y,M,hT,hY,hM,hc⟩:=hh
    change Yᵀ*Y+T=H at hY
    rw [← hY]
    exact (label_witness_bounds hD hτ hb hbias hT Y M hM hc).2.2.2 j
  have heq {B H : Matrix ι ι ℝ} (hh : (B,H)∈s) (J : Finset (Finset ι)) :
      fiber G J τ cap H=unionFiber G J τ H :=
    fiber_eq_union hG J hτ (root_safe hτ (hG.diag_pos (i:=none))) H (hqcap hh)
  have eqG : labelValueGraph η G F A τ b=mapLoss '' pairs := by
    ext z
    constructor
    · rintro ⟨hbias,H,hd,⟨P₀,hP₀⟩,P,hP,hval⟩
      have hh : (z.1,H)∈s:=⟨hbias,hd⟩
      refine ⟨((z.1,H),H,P),⟨⟨⟨hh,?_⟩,rfl⟩,⟨(H,P₀),?_,rfl⟩⟩,Prod.ext rfl hval⟩
      · change P∈convexHull ℝ (fiber G F τ cap H);rwa [heq hh F]
      · change P₀∈fiber G {A} τ cap H;rwa [heq hh {A}]
    · rintro ⟨⟨⟨B,H⟩,K,P⟩,⟨⟨⟨hh,hP⟩,hK⟩,⟨⟨V,Z⟩,hZ,hV⟩⟩,rfl⟩
      change H=K at hK
      change V=K at hV
      subst K;subst V
      refine ⟨hh.1,H,hh.2,⟨Z,?_⟩,P,?_,rfl⟩
      · rw [← heq hh {A}];exact hZ
      · rw [← heq hh F];exact hP
  rw [eqG]
  apply hpair.image_of_continuousOn
  rintro ⟨⟨B,H⟩,K,P⟩ hx
  have hP : P∈convexHull ℝ (fiber G F τ cap K):=hx.1.1.2
  have hv:=fiber_pd G F τ cap K (convexHull_nonempty_iff.mp ⟨P,hP⟩)
  let u' : (Matrix ι ι ℝ × Matrix ι ι ℝ) × (Matrix ι ι ℝ × Fiber.Point ι) := ((B,H),K,P)
  have hsnd : ContinuousAt (fun x : (Matrix ι ι ℝ × Matrix ι ι ℝ) × (Matrix ι ι ℝ × Fiber.Point ι)=>x.2) u':=continuous_snd.continuousAt
  have hval:= (continuous_label_loss (x:=u'.2) hv).comp hsnd
  exact (continuous_fst.comp continuous_fst).continuousAt.continuousWithinAt.prodMk hval.continuousWithinAt

theorem upper_near_label {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (A : Finset ι)
    {τ : ℝ} (hτ : 0<τ) {B : Matrix ι ι ℝ} (Bs : ℕ→Matrix ι ι ℝ) (hb : Tendsto Bs atTop (𝓝 B))
    {ε : ℝ} (hε : 0<ε) : ∀ᶠ n in atTop,labelValue η G F A τ (Bs n)≤labelValue η G F A τ B+ε := by
  let b:=1+∑i,|B i i|
  have hb0 : 0≤b:=by dsimp only [b];positivity
  have hbnd : ∀ᶠ n in atTop,∀i,Bs n i i≤b := by
    apply eventually_all.mpr
    intro i
    have hi : B i i<b := by
      have hh:=(le_abs_self (B i i)).trans (Finset.single_le_sum (fun j _=>abs_nonneg (B j j)) (Finset.mem_univ i))
      dsimp only [b];linarith
    exact (((continuous_apply i).comp (continuous_apply i)).continuousAt.tendsto.comp hb).eventually (ge_mem_nhds hi)
  let q:=labelValue η G F A τ B+ε
  have hq : labelValue η G F A τ B<q:=lt_add_of_pos_right _ hε
  let K:=labelValueGraph η G F A τ b∩(Prod.snd ⁻¹' Ici q)
  have hc : IsCompact K:=(compact_labelValueGraph hG F A hτ hb0).inter_right (isClosed_Ici.preimage continuous_snd)
  have hnot : B∉Prod.fst '' K := by
    rintro ⟨⟨B',z⟩,⟨⟨_,hz⟩,hqz⟩,rfl⟩
    have hu : z≤labelValue η G F A τ B':=le_csSup ⟨_,label_values_bound hG F A hτ B'⟩ (mem_insert_of_mem _ hz)
    exact hq.not_ge ((show q≤z from hqz).trans hu)
  have hev:=hb.eventually ((hc.image continuous_fst).isClosed.isOpen_compl.mem_nhds hnot)
  filter_upwards [hbnd,hev] with n hn hne
  apply csSup_le (insert_nonempty _ _)
  intro z hz
  rcases mem_insert_iff.mp hz with rfl|hz
  · exact (label_nonneg hG F A hτ B).trans hq.le
  · by_contra! h
    exact hne ⟨(Bs n,z),⟨⟨hn,hz⟩,h.le⟩,rfl⟩

end
end ConfidenceBalls.MultiFace
