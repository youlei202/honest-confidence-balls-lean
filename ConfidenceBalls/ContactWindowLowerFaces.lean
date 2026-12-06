module

public import ConfidenceBalls.ContactWindowLowerRegression
public import ConfidenceBalls.ContactWindowLowerGeometry
public import ConfidenceBalls.ContactJumpRegistryLift

/-! Full Gaussian priors for the two physical faces and every mixed
height at contact. Only the free registry receives any mean noise. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MultiGaussian MultiFace TraceGaussian LabelReflection
open scoped Matrix Topology

noncomputable section

def fullAxis (i : Fin 2) : Option (Fin 2)→ℝ:=Pi.single (some i) 1
def fullPrior (G : Full (Fin 2)) (i : Fin 2) (q : ℝ):=G+spike q (fullAxis i)

theorem prior_diag (G : Full (Fin 2)) (i : Fin 2) (q : ℝ) :
    MultiFace.diag (fullPrior G i q)=MultiFace.diag G+spike q (registry i) := by
  ext j k;simp [MultiFace.diag,fullPrior,fullAxis,spike,registry,Pi.single_apply,Matrix.vecMulVec_apply]

theorem fullPrior_pd {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) {q : ℝ} (hq : 0≤q) : (fullPrior G i q).PosDef :=
  hG.add_posSemidef (spike_psd hq _)

theorem full_prior_bound {G S : Full (Fin 2)} (hG : G.PosDef) (hS : S.PosDef) (i : Fin 2) {v z : ℝ} (hv : 0<v) :
    jointAccept (incl (freeFace i)) G v z S ↔ wishartCost v (fullPrior G i (priorVariance v G S (fullAxis i))) S≤z := by
  apply one_free_face hG hS hv (some i) _ (incl_injective _)
  · intro j;cases j with
    | none=>intro h;cases h
    | some j=>exact fun he=>(Finset.mem_erase.mp j.2).1 (Option.some.inj he)
  · intro k hk;cases k with
    | none=>exact ⟨none,rfl⟩
    | some j=>exact ⟨some ⟨j,Finset.mem_erase.mpr ⟨fun h=>hk (congrArg some h),Finset.mem_univ _⟩⟩,rfl⟩

private theorem unit_cost {ι : Type*} [Fintype ι] [DecidableEq ι] (F T : Matrix ι ι ℝ) (hT : T.PosDef) :
    wishartCost 1 F T=divergence F T:=by simpa only [one_smul,one_mul] using cost_scale (G:=F) hT zero_lt_one

theorem matched_competitor {G S : Full (Fin 2)} (hG : G.PosDef) (hS : S.PosDef) (j : Fin 2)
    (hj : jointAccept (incl (freeFace j)) G 1 1 S)
    (hcost : freeRate (Fin 2) 1 (MultiFace.diag G) (registry j) (MultiFace.diag S)=1) :
    let q:=priorVariance 1 (MultiFace.diag G) (MultiFace.diag S) (registry j)
    pullStudy S=extendedRegistry (fullPrior G j q) (MultiFace.diag S) := by
  let Gd:=MultiFace.diag G
  let H:=MultiFace.diag S
  let e:=registry j
  let q:=priorVariance 1 G S (fullAxis j)
  let F:=fullPrior G j q
  have hq : 0≤q:=div_nonneg (le_max_left ..) zero_le_one
  have hF : F.PosDef:=fullPrior_pd hG j hq
  have hs : wishartCost 1 F S≤1:=(full_prior_bound hG hS j zero_lt_one).mp hj
  have hD : Gd.PosDef:=hG.submatrix (Option.some_injective _)
  have hH : H.PosDef:=hS.submatrix (Option.some_injective _)
  have hne : e≠0:=by intro he;have h:=congrFun he j;simp [e,registry] at h
  obtain ⟨hl,hu⟩:=free_gaussian_min (0:Fin 2) zero_lt_one hD hH hne hq
  have hm:=cost_marginal hF hS some (Option.some_injective _) zero_lt_one
  change wishartCost 1 (MultiFace.diag F) H≤wishartCost 1 F S at hm
  have heF : MultiFace.diag F=Gd+spike q e:=prior_diag G j q
  rw [heF] at hm
  have eqn : freeRate (Fin 2) 1 Gd e H=wishartCost 1 (Gd+spike q e) H:=le_antisymm hl ((hm.trans hs).trans_eq hcost.symm)
  have heq:=hu.mp eqn
  dsimp only
  rw [←heq]
  apply unique_registry_lift hF hS
  rw [←unit_cost F S hS,←unit_cost _ H hH,heF,←eqn]
  exact hs.trans_eq hcost.symm

theorem mixed_witness {G : Full (Fin 2)} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j) {c : ℝ} (hc : 0≤c)
    (hw : c<mixedProgram G 1 (squaredContact 1 (MultiFace.diag G) i j) i j) :
    let H:=point 1 (MultiFace.diag G) i j
    let q:=priorVariance 1 (MultiFace.diag G) H (registry j)
    ∃ (S V : Full (Fin 2)) (a Q : ℝ), S.PosDef ∧ V.PosDef ∧ MultiFace.diag S=H ∧ MultiFace.diag V=H ∧
      0≤a ∧ a≤1 ∧ 0≤Q ∧ divergence (fullPrior G i Q) S<1 ∧ pullStudy V=extendedRegistry (fullPrior G j q) H ∧
      c<Fiber.value H (a • pt S+(1-a) • pt V) := by
  let D:=MultiFace.diag G
  let H:=point 1 D i j
  let b:=squaredContact 1 D i j
  have hD : D.PosDef:=hG.submatrix (Option.some_injective _)
  have hpoint:=point_spec hD zero_lt_one i j hij
  have geom:=paper_contact_geometry hD zero_lt_one i j hij
  obtain ⟨z,hz,hz'⟩:=exists_lt_of_lt_csSup (insert_nonempty 0 (mixedValues G 1 b i j)) hw
  rcases mem_insert_iff.mp hz with rfl|⟨H',S,V,a,hN,hs,hv,hSH,hVH,ha,ha',rfl⟩
  · exact (hc.not_gt hz').elim
  have hV : V.PosDef:=by obtain ⟨T,ht,hp,_⟩:=hv;have h:=ht.add_posSemidef hp;rwa [show T+(V-T)=V by abel] at h
  have hS : S.PosDef:=by obtain ⟨T,ht,hp,_⟩:=hs;have hh:=ht.add_posSemidef hp;rwa [show T+(S-T)=S by abel] at hh
  have hH' : H'.PosDef:=hVH ▸ hV.submatrix (Option.some_injective _)
  have hj:=(slice_projection hG zero_lt_one j hH').mp ⟨V,hv,hVH⟩
  have eqH : H'=H:=geom.2.1.unique ⟨hH',hN,hj⟩ ⟨hpoint.1,hpoint.2.2.1,hpoint.2.2.2⟩
  rw [eqH] at hSH hVH hz'
  have ea := (geom.2.2.1 H hpoint.1 hpoint.2.2.1 hpoint.2.2.2).2
  have heV:=matched_competitor hG hV j hv (by rw [hVH];exact ea)
  rw [hVH] at heV
  obtain ⟨z,hz,T,hT,hTH⟩:=strict_own_slice hG zero_lt_one i j hij
  let S' (t:ℝ):=(1-t) • S+t • T
  have lim : Tendsto (fun t=>Fiber.value H (a • pt (S' t)+(1-a) • pt V)) (𝓝 0) (𝓝 (Fiber.value H (a • pt S+(1-a) • pt V))) := by
    have hh : Continuous (fun t=>Fiber.value H (a • pt (S' t)+(1-a) • pt V)):=(Fiber.continuous_value H).comp
      (show Continuous (fun t:ℝ=>a • pt (S' t)+(1-a) • pt V) by dsimp [S',pt];fun_prop)
    simpa [S'] using hh.continuousAt (x:=(0:ℝ)) |>.tendsto
  have hleft := (lim.eventually (lt_mem_nhds hz')).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), t<1:=(gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hpositive : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
  obtain ⟨t,htt,ht,ht'⟩:= (hleft.and (hpositive.and hsmall)).exists
  have ht0 : 0<t:=ht 
  have hmix:=joint_mix_cost (incl (freeFace i)) G zero_lt_one hs hT (sub_nonneg.mpr ht'.le) ht0.le (show 1-t+t=1 by ring)
  have hSp : (S' t).PosDef:=by
    obtain ⟨U,hU,hp,_⟩:=hmix
    have hh:=hU.add_posSemidef hp
    rwa [show U+((1-t) • S+t • T-U)=S' t by dsimp [S'];abel] at hh
  let Q:=priorVariance 1 G (S' t) (fullAxis i)
  have hcost:=(full_prior_bound hG hSp i zero_lt_one).mp hmix
  rw [unit_cost _ _ hSp] at hcost
  have he : MultiFace.diag (S' t)=H:=by change (1-t) • MultiFace.diag S+t • MultiFace.diag T=H;rw [hSH,hTH,←add_smul,sub_add_cancel,one_smul]
  exact ⟨S' t,V,a,Q,hSp,hV,he,hVH,ha,ha',div_nonneg (le_max_left ..) zero_le_one,
    hcost.trans_lt (by nlinarith only [mul_pos (sub_pos.mpr hz) ht0]),heV,htt⟩

end
end ConfidenceBalls.Contact
