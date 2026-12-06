module

public import ConfidenceBalls.ContactJumpLiftGeneral
public import ConfidenceBalls.GaussianLabelCurve

/-! Face-pair witnesses and a continuous lower bound for the mixed
program at the identification threshold of any two-registry design. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Matrix Set Real Filter MultiGaussian MultiFace TraceGaussian LabelReflection
open scoped Matrix Topology

noncomputable section

def registryRows := selectRows (some : Fin 2→Option (Fin 2))
def registryMean (i : Fin 2) (j : Option (Fin 2)) : ℝ := j.elim 0 (registry i)

theorem registry_project (G : Full (Fin 2)) : registryRows*G*registryRowsᵀ=MultiFace.diag G := select_block some G

theorem registry_project_mean (i : Fin 2) : registryRows*ᵥregistryMean i=registry i := by
  funext j
  simp [registryRows,registryMean,selectRows,Matrix.mulVec,dotProduct]

def registryWitness (v : ℝ) (G : Full (Fin 2)) (H : RegistryGram) (i : Fin 2) :=
  witnessGram G registryRows v H (freeLength v (MultiFace.diag G) H (registry i)) (registry i) (registryMean i)

theorem registryWitness_accept {G : Full (Fin 2)} (hG : G.PosDef) {H : RegistryGram} (hH : H.PosDef)
    {v : ℝ} (hv : 0<v) (i : Fin 2) (h : freeRate (Fin 2) v (MultiFace.diag G) (registry i) H≤1) :
    MultiFace.diag (registryWitness v G H i)=H ∧ jointAccept (incl (freeFace i)) G v 1 (registryWitness v G H i) := by
  let e:=registry i
  let D:=MultiFace.diag G
  let b:=freeLength v D H e
  have hd : D.PosDef := hG.submatrix (Option.some_injective _)
  have he : e≠0 := by intro hf;have hh:=congrFun hf i;simp [e,registry] at hh
  have hu : rankRate (Fin 2) v D e b H≤1 := (free_affine_support (0:Fin 2) hv hd hH he).1.symm.le.trans h
  have hx:=witness_face (0:Fin 2) hG registryRows ((registry_project G).symm ▸ hd) hH hv
    (show 0≤b from le_max_left ..) e (registryMean i) (registry_project_mean i) (incl (freeFace i)) (incl_injective _)
    (fun z=>by cases z with
               | none=>rfl
               | some j=>simp [incl,registryMean,registry,(Finset.mem_erase.mp j.property).1])
  dsimp only at hx
  rw [registry_project,registry_project G] at hx
  obtain ⟨eqn,T,hT,hr,hh⟩:=hx
  exact ⟨eqn,T,hT,hr,hh.trans hu⟩

theorem registryWitness_continuous {v : ℝ} (hv : 0<v) {G : Full (Fin 2)} (hG : G.PosDef) {H : RegistryGram}
    (hH : H.PosDef) (i : Fin 2) :
    ContinuousAt (fun x : ℝ×Full (Fin 2)×RegistryGram=>registryWitness x.1 x.2.1 x.2.2 i) (v,G,H) := by
  have hd : (MultiFace.diag G).PosDef := hG.submatrix (Option.some_injective _)
  have he : registry i≠0 := by intro hf;have hh:=congrFun hf i;simp [registry] at hh
  have dc : Continuous (fun x : ℝ×Full (Fin 2)×RegistryGram=>MultiFace.diag x.2.1) := by unfold MultiFace.diag Matrix.submatrix;fun_prop
  have hc : ContinuousAt (fun x : ℝ×Full (Fin 2)×RegistryGram=>(x.1,MultiFace.diag x.2.1,x.2.2)) (v,G,H) :=
    (continuous_fst.prodMk (dc.prodMk continuous_snd.snd)).continuousAt
  have bc := (freeLength_continuous (v:=v) (H:=H) hd he).comp (x:=(v,G,H)) hc
  exact witnessGram_continuous continuous_snd.fst.continuousAt continuous_snd.snd.continuousAt continuous_fst.continuousAt bc
    registryRows ((registry_project G).symm ▸ hd) hH hv (le_max_left ..) (registry i) _

def registryMixture (v : ℝ) (G : Full (Fin 2)) (H : RegistryGram) (i j : Fin 2) :=
  Fiber.value H ((1/2:ℝ) • pt (registryWitness v G H i)+(1/2:ℝ) • pt (registryWitness v G H j))

theorem registryMixture_continuous {v : ℝ} (hv : 0<v) {G : Full (Fin 2)} (hG : G.PosDef) {H : RegistryGram}
    (hH : H.PosDef) (i j : Fin 2) :
    ContinuousAt (fun x : ℝ×Full (Fin 2)×RegistryGram=>registryMixture x.1 x.2.1 x.2.2 i j) (v,G,H) := by
  let a:=(v,G,H)
  let W (k : Fin 2) (x : ℝ×Full (Fin 2)×RegistryGram):=pt (registryWitness x.1 x.2.1 x.2.2 k)
  have pc : Continuous (pt (ι:=Fin 2)) := by unfold pt;fun_prop
  have wc (k : Fin 2) : ContinuousAt (W k) a := pc.continuousAt.comp (registryWitness_continuous hv hG hH k)
  let Z (x : ℝ×Full (Fin 2)×RegistryGram) := (1/2:ℝ) • W i x+(1/2:ℝ) • W j x
  have zc : ContinuousAt Z a := ((continuousAt_const (y:=(1/2:ℝ))).smul (wc i)).add ((continuousAt_const (y:=(1/2:ℝ))).smul (wc j))
  have hi : ContinuousAt (fun x : ℝ×Full (Fin 2)×RegistryGram=>x.2.2⁻¹) a := (continuousAt_matrix_inv H (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hH.det_pos.ne')).comp continuous_snd.snd.continuousAt
  have hc : Continuous (fun z : RegistryGram×(Fin 2→ℝ)=>Gram.loss z.1 z.2) := by unfold Gram.loss Matrix.mulVec dotProduct;fun_prop
  exact zc.fst.sub (hc.continuousAt.comp (hi.prodMk zc.snd))

def contactWitness (v : ℝ) (G : Full (Fin 2)) (i j : Fin 2) :=
  registryMixture v G (point v (MultiFace.diag G) i j) i j

set_option maxHeartbeats 1000000 in
theorem contactWitness_tendsto {α : Type*} {l : Filter α} {v : ℝ} (hv : 0<v) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2) (hij : i≠j) {vs : α→ℝ} {Gs : α→Full (Fin 2)} (vs' : Tendsto vs l (𝓝 v)) (Gs' : Tendsto Gs l (𝓝 G))
    (hvs : ∀ᶠ n in l,0<vs n) (hGs : ∀ᶠ n in l,(Gs n).PosDef) :
    Tendsto (fun n=>contactWitness (vs n) (Gs n) i j) l (𝓝 (contactWitness v G i j)) := by
  let D:=MultiFace.diag G
  let Ds (n : α):=MultiFace.diag (Gs n)
  let H:=point v D i j
  let Hs (n : α):=point (vs n) (Ds n) i j
  have gs : Tendsto Ds l (𝓝 D) := (show Continuous (MultiFace.diag (ι:=Fin 2)) by unfold MultiFace.diag Matrix.submatrix;fun_prop).continuousAt.tendsto.comp Gs'
  have gd : D.PosDef:=hG.submatrix (Option.some_injective _)
  have ge : ∀ᶠ n in l,(Ds n).PosDef := hGs.mono (fun _ hg=>hg.submatrix (Option.some_injective _))
  have hs:=design_contact_tendsto hv gd i j hij (vs:=vs) (Gs:=Ds) vs' gs hvs ge
  have hp : Tendsto Hs l (𝓝 H) := continuous_fst.continuousAt.tendsto.comp hs
  have HH : H.PosDef := (point_spec gd hv i j hij).1
  let F (z : ℝ×Full (Fin 2)×RegistryGram):=registryMixture z.1 z.2.1 z.2.2 i j
  have hc : ContinuousAt F (v,G,H) := registryMixture_continuous hv hG HH i j
  change Tendsto (F ∘ fun n=>(vs n,Gs n,Hs n)) l (𝓝 (F (v,G,H)))
  exact hc.tendsto.comp (vs'.prodMk_nhds (Gs'.prodMk_nhds hp))

theorem contactWitness_le {G : Full (Fin 2)} (hG : G.PosDef) {v : ℝ} (hv : 0<v)
    (i j : Fin 2) (hij : i≠j) :
    contactWitness v G i j ≤ mixedProgram G v (squaredContact v (MultiFace.diag G) i j) i j := by
  let D:=MultiFace.diag G
  let b:=squaredContact v D i j
  let H:=point v D i j
  have gd : D.PosDef:=hG.submatrix (Option.some_injective _)
  have hpt:=point_spec gd hv i j hij
  have hn : rankRate (Fin 2) v D (registry i) b H≤1:=hpt.2.2.1
  have hm : freeRate (Fin 2) v D (registry i) H≤1 := by
    have hr := (rank_accept (0:Fin 2) gd hpt.1 hv hpt.2.1 (registry i)).mpr hn
    apply csInf_le (s:={z : ℝ | ∃ b≥0, orbitAccept (Fin 2) D v z H (spike b (registry i))})
    · exact ⟨0,fun _ ⟨_,_,h⟩=>accepted_nonneg hv gd h⟩
    · exact ⟨b,hpt.2.1,hr⟩
  have hi:=registryWitness_accept hG hpt.1 hv i hm
  have hj:=registryWitness_accept hG hpt.1 hv j hpt.2.2.2
  have hmem : contactWitness v G i j∈mixedValues G v b i j :=
    ⟨H,_,_,1/2,hn,hi.2,hj.2,hi.1,hj.1,by norm_num,by norm_num,by rw [show 1-1/2=(1/2:ℝ) by norm_num];rfl⟩
  apply le_csSup _ (mem_insert_of_mem _ hmem)
  apply (show BddAbove (labelValues (Fin 2) G (twoFaces i j) (freeFace i) v (spike b (registry i))) from ⟨_,label_values_bound hG _ _ hv _⟩).mono
  rw [two_values (0:Fin 2) hG hv hpt.2.1 i j]
  exact insert_subset_insert (subset_union_right (s:=oneValues G v b i))

end
end ConfidenceBalls.Contact
