module

public import ConfidenceBalls.GaussianOrbitCompact

/-! Compact graph of attainable objective values on bounded bias Grams.
This gives the upper semicontinuity required by the statistical upper
bound along sequences with a finite limiting Gram. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem continuousAt_schur {S : Full ι} (h : S.PosDef) :
    ContinuousAt (fun W : Full ι=>Fiber.value (diag W) (pt W)) S := by
  have hp : (diag S).PosDef:=h.submatrix (Option.some_injective ι)
  have hi:=continuousAt_matrix_inv (diag S) (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hp.det_pos.ne')
  have hf : Continuous (fun z : Matrix ι ι ℝ × (ι→ℝ)=>Gram.loss z.1 z.2):=by
    unfold Gram.loss Matrix.mulVec dotProduct;fun_prop
  have he : Continuous (fun T : Full ι=>diag T):=continuous_extract.fst
  have hp' : Continuous (fun T : Full ι=>pt T):=continuous_extract.snd
  exact hp'.fst.continuousAt.sub (hf.continuousAt.comp ((hi.comp he.continuousAt).prodMk hp'.snd.continuousAt))

def valueGraph (G : Full ι) (τ b : ℝ) : Set (Matrix ι ι ℝ × ℝ) :=
  {z | (∀i,z.1 i i≤b) ∧ z.2∈configurationValues G τ z.1}

theorem compact_valueGraph {G : Full ι} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) :
    IsCompact (valueGraph G τ b) := by
  let c:=max (configurationBound G τ) (nominalDiagCap ι τ b)
  let C:={S : Full ι | (∀i,S i i≤c) ∧ jointAccept (anchorOnly ι) G τ 1 S}
  let K:=(nominalGraph ι τ b ×ˢ C)∩{z | z.1.2=diag z.2}
  let F (z : (Matrix ι ι ℝ × Matrix ι ι ℝ) × Full ι):=(z.1.1,Fiber.value (diag z.2) (pt z.2))
  have hk : IsCompact K:=((compact_nominalGraph hτ hb).prod (compact_joint G (anchorOnly ι) hτ 1 c)).inter_right
    (isClosed_eq (continuous_snd.comp continuous_fst) (continuous_extract.fst.comp continuous_snd))
  have hd : ContinuousOn F K := by
    intro z hz
    obtain ⟨T,ht,hs,_⟩:=hz.1.2.2
    have hp : z.2.PosDef:=by simpa only [add_sub_cancel] using ht.add_posSemidef hs
    exact (continuous_fst.comp continuous_fst).continuousAt.continuousWithinAt.prodMk
      ((continuousAt_schur hp).comp continuous_snd.continuousAt).continuousWithinAt
  have he : valueGraph G τ b=F '' K := by
    ext z
    constructor
    · rintro ⟨hB,S,hs,hD,hv⟩
      have hh : ∀j,(diag S) j j≤nominalDiagCap ι τ b := by
        obtain ⟨T,Y,M,hT,hY,hM,hc⟩:=hD
        rw [← hY]
        exact (nominal_witness_bounds hτ hb hB hT Y M hM hc).2.2.2
      have hcap (i : Option ι) : S i i≤c := by
        cases i with
        | none=>exact (configuration_cap hG hτ hs).trans (le_max_left ..)
        | some i=>exact (hh i).trans (le_max_right ..)
      exact ⟨((z.1,diag S),S),⟨⟨⟨hB,hD⟩,hcap,hs⟩,rfl⟩,Prod.ext rfl hv⟩
    · rintro ⟨⟨⟨B,H⟩,S⟩,⟨⟨⟨hB,hD⟩,_,hs⟩,he⟩,rfl⟩
      exact ⟨hB,S,hs,he ▸ hD,rfl⟩
  rw [he];exact hk.image_of_continuousOn hd

theorem upper_near_configuration {G : Full ι} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ)
    {B : Matrix ι ι ℝ} (Bs : ℕ→Matrix ι ι ℝ) (hb : Tendsto Bs atTop (𝓝 B)) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,configurationValue G τ (Bs n)≤configurationValue G τ B+ε := by
  let b:=1+∑i,|B i i|
  have hb0 : 0≤b:=by dsimp only [b];positivity
  have hbnd : ∀ᶠ n in atTop,∀i,Bs n i i≤b := by
    apply eventually_all.mpr
    intro i
    have hi : B i i<b := by
      have hh:=(le_abs_self (B i i)).trans (Finset.single_le_sum (fun j _=>abs_nonneg (B j j)) (Finset.mem_univ i))
      dsimp only [b];linarith
    exact (((continuous_apply i).comp (continuous_apply i)).continuousAt.tendsto.comp hb).eventually (ge_mem_nhds hi)
  let q:=configurationValue G τ B+ε
  have hq : configurationValue G τ B<q:=lt_add_of_pos_right _ hε
  let K:=valueGraph G τ b∩(Prod.snd ⁻¹' Ici q)
  have hc : IsCompact K:=(compact_valueGraph hG hτ hb0).inter_right (isClosed_Ici.preimage continuous_snd)
  have hnot : B∉Prod.fst '' K := by
    rintro ⟨⟨B',z⟩,⟨⟨_,hz⟩,hqz⟩,rfl⟩
    have hu : z≤configurationValue G τ B':=le_csSup ⟨_,configuration_bounded hG hτ B'⟩ (mem_insert_of_mem _ hz)
    exact hq.not_ge ((show q≤z from hqz).trans hu)
  have hev:=hb.eventually ((hc.image continuous_fst).isClosed.isOpen_compl.mem_nhds hnot)
  filter_upwards [hbnd,hev] with n hn hne
  apply csSup_le (insert_nonempty _ _)
  intro z hz
  rcases mem_insert_iff.mp hz with rfl|hz
  · exact (configuration_nonneg hG hτ B).trans hq.le
  · by_contra! h
    exact hne ⟨(Bs n,z),⟨⟨hn,hz⟩,h.le⟩,rfl⟩

end
end ConfidenceBalls.MultiFace
