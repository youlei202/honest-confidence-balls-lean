module

public import ConfidenceBalls.ContactJumpContinuityBox

/-! Continuity of the maximal feasible bias and of the unique diagnostic
at contact under simultaneous changes in covariance and dimension ratio. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Matrix Set Real Filter MultiGaussian MultiFace TraceGaussian
open scoped Matrix Topology

noncomputable section

theorem design_contact_tendsto {α : Type*} {l : Filter α} {v : ℝ} (hv : 0<v) {G : DiagnosticMatrix} (hG : G.PosDef)
    (i j : Fin 2) (hij : i≠j) {vs : α→ℝ} {Gs : α→DiagnosticMatrix}
    (vs' : Tendsto vs l (𝓝 v)) (Gs' : Tendsto Gs l (𝓝 G)) (hvs : ∀ᶠ n in l,0<vs n) (hGs : ∀ᶠ n in l,(Gs n).PosDef) :
    Tendsto (fun n=>(point (vs n) (Gs n) i j,squaredContact (vs n) (Gs n) i j)) l (𝓝 (point v G i j,squaredContact v G i j)) := by
  let V:=squaredContact v G i j
  let Z (n : α):=(point (vs n) (Gs n) i j,squaredContact (vs n) (Gs n) i j)
  let v₀:=v/2
  let v₁:=v+1
  let μ:=G.det/2
  let U:=G.trace+1
  have v₀p : 0<v₀ := half_pos hv
  have v₁p : 0<v₁ := by dsimp [v₁];positivity
  have μp : 0<μ := half_pos hG.det_pos
  have Up : 0<U := by dsimp [U];linarith only [hG.posSemidef.trace_nonneg]
  have cev := (show Continuous (fun X : DiagnosticMatrix=>X.trace) by fun_prop).continuousAt.tendsto.comp Gs'
  have dev := (show Continuous (fun X : DiagnosticMatrix=>X.det) by fun_prop).continuousAt.tendsto.comp Gs'
  obtain ⟨S,hs,hps,hb⟩:=local_common_box v₀p v₁p μp Up i j hij
  have hmem : ∀ᶠ n in l,Z n∈commonDiagnostics (Fin 2) (vs n) (Gs n) (registry i) (registry j) := by
    filter_upwards [hvs,hGs] with n hn hg using point_spec hg hn i j hij
  have hh : ∀ᶠ n in l,Z n∈S := by
    filter_upwards [hGs,hmem,vs'.eventually (le_mem_nhds (half_lt_self hv)),vs'.eventually (ge_mem_nhds (lt_add_one v)),
      dev.eventually (le_mem_nhds (half_lt_self hG.det_pos)),cev.eventually (ge_mem_nhds (lt_add_one G.trace))] with n hg hm hl hu hd ht
    exact hb hg hl hu ht hd hm
  let e:=registry i
  let f:=registry j
  have hne : f≠0 := by intro hf;have he:=congrFun hf j;simp [f,registry] at he
  have geom:=paper_contact_geometry hG hv i j hij
  have hpt:=point_spec hG hv i j hij
  apply hs.tendsto_nhds_of_unique_mapClusterPt hh
  intro z hz hcl
  let l':=comap Z (𝓝 z)⊓l
  have : l'.NeBot := neBot_inf_comap_iff_map'.mpr hcl
  have z' : Tendsto Z l' (𝓝 z) := tendsto_comap.mono_left inf_le_left
  have zf : Tendsto (fun n=>(Z n).1) l' (𝓝 z.1) := continuous_fst.continuousAt.tendsto.comp z'
  have zs : Tendsto (fun n=>(Z n).2) l' (𝓝 z.2) := continuous_snd.continuousAt.tendsto.comp z'
  have l'le : l'≤l := inf_le_right
  have hm := hmem.filter_mono l'le
  obtain ⟨hp,hbz⟩:=hps z hz
  have rn:=rank_rate_tendsto (0:Fin 2) e hv hbz hG hp (vs'.mono_left l'le) (Gs'.mono_left l'le) zf zs
    (hvs.filter_mono l'le) (hGs.filter_mono l'le) (hm.mono (fun _ h=>h.1)) (hm.mono (fun _ h=>h.2.1))
  have fr:=free_rate_tendsto (0:Fin 2) hne hv hG hp (vs'.mono_left l'le) (Gs'.mono_left l'le) zf
    (hvs.filter_mono l'le) (hGs.filter_mono l'le) (hm.mono (fun _ h=>h.1))
  have hN : rankRate (Fin 2) v G e z.2 z.1≤1 := le_of_tendsto rn (hm.mono (fun _ h=>h.2.2.1))
  have hJ : freeRate (Fin 2) v G f z.1≤1 := le_of_tendsto fr (hm.mono (fun _ h=>h.2.2.2))
  have hu : z.2≤V := (geom.2.2.2 _ hbz).2.mp ⟨_,hp,hN,hJ⟩
  have hlow : V≤z.2 := by
    apply le_of_forall_lt_imp_le_of_dense
    intro w hw
    by_cases hw₀ : 0≤w
    · obtain ⟨A,hA,h1,h2⟩:=(geom.2.2.2 w hw₀).1.mpr hw
      have r':=rank_rate_tendsto (0 : Fin 2) e hv hw₀ hG hA vs' Gs' tendsto_const_nhds tendsto_const_nhds hvs hGs
        (Eventually.of_forall (fun _=>hA)) (Eventually.of_forall (fun _=>hw₀))
      have f':=free_rate_tendsto (0 : Fin 2) hne hv hG hA vs' Gs' tendsto_const_nhds hvs hGs (Eventually.of_forall (fun _=>hA))
      have hs' : ∀ᶠ n in l,w≤(Z n).2 := by
        filter_upwards [hvs,hGs,r'.eventually (ge_mem_nhds h1),f'.eventually (ge_mem_nhds h2)] with n hvn hgn hrn hfn
        exact ((paper_contact_geometry hgn hvn i j hij).2.2.2 w hw₀).2.mp ⟨A,hA,hrn,hfn⟩
      exact le_of_tendsto_of_tendsto tendsto_const_nhds zs (hs'.filter_mono l'le)
    · exact (le_of_not_ge hw₀).trans hbz
  have he:=le_antisymm hu hlow
  have hz' : z.1=point v G i j := geom.2.1.unique ⟨hp,(by rw [←he];exact hN : rankRate (Fin 2) v G e V z.1≤1),hJ⟩
    ⟨hpt.1,hpt.2.2.1,hpt.2.2.2⟩
  exact Prod.ext hz' he

end
end ConfidenceBalls.Contact
