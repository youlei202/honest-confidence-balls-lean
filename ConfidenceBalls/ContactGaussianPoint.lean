module

public import ConfidenceBalls.ContactGaussianDimension

/-! Continuity of the unique diagnostic at contact in the dimension ratio,
using the common transfer of the two variational sublevels. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

abbrev DiagnosticMatrix:=Matrix (Fin 2) (Fin 2) ℝ

def point (v : ℝ) (G : DiagnosticMatrix) (i j : Fin 2) : DiagnosticMatrix :=
  Classical.epsilon (fun H : DiagnosticMatrix=>(H,squaredContact v G i j)∈commonDiagnostics (Fin 2) v G (registry i) (registry j))

theorem point_spec {G : DiagnosticMatrix} (hG : G.PosDef) {v : ℝ} (hv : 0<v) (i j : Fin 2) (hij : i≠j) :
    (point v G i j,squaredContact v G i j)∈commonDiagnostics (Fin 2) v G (registry i) (registry j) := by
  obtain ⟨c,hc,hb⟩:=registryContact hG hv i j hij
  rw [hb] at hc
  change (Classical.epsilon (fun H : DiagnosticMatrix=>(H,squaredContact v G i j)∈commonDiagnostics (Fin 2) v G (registry i) (registry j)),_)∈_
  exact Classical.epsilon_spec (p := fun H : DiagnosticMatrix=>(H,squaredContact v G i j)∈commonDiagnostics (Fin 2) v G (registry i) (registry j)) ⟨c.point,hc⟩

private theorem unique_fiber_tendsto {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {l : Filter α} {S : Set (X×Y)} (hc : IsCompact S) {u : α→X} {v : α→Y} {x : X} {y : Y}
    (hu : ∀ᶠ n in l,(u n,v n)∈S) (hv : Tendsto v l (𝓝 y)) (hx : ∀ z, (z,y)∈S → z=x) :
    Tendsto u l (𝓝 x) := by
  apply tendsto_nhds.mpr
  intro U hU hxU
  let V:=Prod.snd '' (S∩Prod.fst ⁻¹' Uᶜ)
  have hcV : IsClosed V:=((hc.inter_right (hU.isClosed_compl.preimage continuous_fst)).image continuous_snd).isClosed
  have hn : y∉V := by
    rintro ⟨⟨z,w⟩,⟨hz,huz⟩,rfl⟩
    exact huz (hx z hz ▸ hxU)
  filter_upwards [hu,hv.eventually (hcV.isOpen_compl.mem_nhds hn)] with n hm hV
  by_contra hf
  exact hV ⟨(u n,v n),⟨hm,hf⟩,rfl⟩

theorem point_continuous {G : DiagnosticMatrix} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ)
    (i j : Fin 2) (hij : i≠j) : ContinuousAt (fun v=>point v G i j) τ := by
  let p (v : ℝ):=min 1 (τ/v)
  let H (v : ℝ):=point v G i j
  let B (v : ℝ):=squaredContact v G i j
  let U (v : ℝ):=dimensionTransfer v τ (p v) G (H v)
  have hp : Tendsto p (𝓝 τ) (𝓝 1) := by
    have hh : ContinuousAt p τ:=continuousAt_const.min (continuousAt_const.div continuousAt_id hτ.ne')
    simpa [p,hτ.ne'] using hh.tendsto
  have hb : Tendsto B (𝓝 τ) (𝓝 (B τ)):=contact_continuous hG hτ i j hij
  have he : ∀ᶠ v in 𝓝 τ,(U v,p v*B v)∈commonDiagnostics (Fin 2) τ G (registry i) (registry j) := by
    filter_upwards [lt_mem_nhds hτ] with v hv
    have hne : registry j≠0:=by intro hf;have hh:=congrFun hf j;simp [registry] at hh
    exact dimension_common_transfer (0 : Fin 2) hG hne hv hτ (lt_min zero_lt_one (div_pos hτ hv)) (min_le_left ..)
      ((le_div_iff₀ hv).mp (min_le_right ..)) (point_spec hG hv i j hij)
  have hn : registry j≠0:=by intro hf;have hh:=congrFun hf j;simp [registry] at hh
  have hs (r : Fin 2) : registry i r=0 ∨ registry j r=0 := by
    by_cases h : r=i
    · right;subst r;simp [registry,hij]
    · left;simp [registry,h]
  have hc:=compact_common (0 : Fin 2) hG hτ hn (show ∃ r, registry i r=1 from ⟨i,by simp [registry]⟩) hs
  have hU : Tendsto U (𝓝 τ) (𝓝 (H τ)) := by
    apply unique_fiber_tendsto hc he (by simpa using hp.mul hb)
    intro X hx
    have hg:=(paper_contact_geometry hG hτ i j hij).2.1
    have hq:=point_spec hG hτ i j hij
    exact hg.unique ⟨hx.1,hx.2.2.1,hx.2.2.2⟩ ⟨hq.1,hq.2.2.1,hq.2.2.2⟩
  have hrest : Tendsto (fun v=> (τ-p v*v) • G) (𝓝 τ) (𝓝 0) := by
    simpa only [id_eq,one_mul,sub_self,zero_smul] using ((tendsto_const_nhds (x := τ)).sub (hp.mul (tendsto_id (x := 𝓝 τ)))).smul (tendsto_const_nhds (x := G))
  have hrec : Tendsto (fun v=>(p v)⁻¹ • (U v-(τ-p v*v) • G)) (𝓝 τ) (𝓝 (H τ)) := by
    simpa only [inv_one,sub_zero,one_smul] using (hp.inv₀ one_ne_zero).smul (hU.sub hrest)
  apply hrec.congr'
  filter_upwards [lt_mem_nhds hτ] with v hv
  have hpos : 0<p v:=lt_min zero_lt_one (div_pos hτ hv)
  change (p v)⁻¹ • ((p v • H v+(τ-p v*v) • G)-(τ-p v*v) • G)=H v
  rw [add_sub_cancel_right,smul_smul,inv_mul_cancel₀ hpos.ne',one_smul]

end
end ConfidenceBalls.Contact
