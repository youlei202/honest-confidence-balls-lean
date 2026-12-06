module

public import ConfidenceBalls.GaussianOrbitConvex
public import ConfidenceBalls.GaussianFaceEmpty

/-! Measurable minimization over the complete diagnostic fiber. A finite
bound on the anchor holds on every fiber. A diagnostic may be arbitrarily
large and the same selector is defined on the whole space. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def anchorOnly (ι : Type*) (_ : Unit) : Option ι:=none

def configurationFiber (G : Full ι) (τ : ℝ) (H : Matrix ι ι ℝ) : Set (Fiber.Point ι) :=
  {P | ∃ S : Full ι,jointAccept (anchorOnly ι) G τ 1 S ∧ diag S=H ∧ pt S=P}

def configurationBound (G : Full ι) (τ : ℝ) := Radial.upperRadius τ 0 1*G none none

theorem configuration_cap {G : Full ι} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ) {S : Full ι}
    (h : jointAccept (anchorOnly ι) G τ 1 S) : S none none≤configurationBound G τ := by
  let f:=anchorOnly ι
  have hh:=reliable_marginal hG f (fun _ _ _=>Subsingleton.elim ..) id Function.injective_id hτ h
  exact scalar_le_cut hτ (hG.diag_pos (i := none)) (root_safe hτ (hG.diag_pos (i := none))) hh

theorem convex_configuration_fiber (G : Full ι) {τ : ℝ} (hτ : 0<τ) (H : Matrix ι ι ℝ) :
    Convex ℝ (configurationFiber G τ H) := by
  rintro P ⟨S,hs,hd,rfl⟩ Q ⟨T,ht,he,rfl⟩ a b ha hb hab
  refine ⟨a•S+b•T,convex_joint _ _ hτ _ hs ht ha hb hab,?_,rfl⟩
  change a•diag S+b•diag T=H
  rw [hd,he,← add_smul,hab,one_smul]

theorem configuration_pd {G : Full ι} {τ : ℝ} {H : Matrix ι ι ℝ}
    (h : (configurationFiber G τ H).Nonempty) : H.PosDef := by
  obtain ⟨_,S,⟨T,ht,hs,_⟩,rfl,_⟩:=h
  have hp : S.PosDef:=by simpa only [add_sub_cancel] using ht.add_posSemidef hs
  exact hp.submatrix (Option.some_injective ι)

def boundedGraph (G : Full ι) (τ b : ℝ) : Set (Matrix ι ι ℝ × Fiber.Point ι) :=
  extract '' {S : Full ι | (∀i,S i i≤b) ∧ jointAccept (anchorOnly ι) G τ 1 S}

theorem compact_boundedGraph (G : Full ι) {τ : ℝ} (hτ : 0<τ) (b : ℝ) :
    IsCompact (boundedGraph G τ b) := (compact_joint G (anchorOnly ι) hτ 1 b).image continuous_extract

theorem configuration_graph (G : Full ι) {τ : ℝ} (hτ : 0<τ) :
    IsSigmaCompact {v : Matrix ι ι ℝ × Fiber.Point ι | v.2∈configurationFiber G τ v.1} := by
  have eqU : {v : Matrix ι ι ℝ × Fiber.Point ι | v.2∈configurationFiber G τ v.1}=
      ⋃n : ℕ,boundedGraph G τ n := by
    ext z
    constructor
    · rintro ⟨S,hs,he,hp⟩
      obtain ⟨n,hn⟩:=exists_nat_ge (∑i,|S i i|)
      refine mem_iUnion.mpr ⟨n,S,⟨fun i=>?_,hs⟩,Prod.ext he hp⟩
      exact (le_abs_self _).trans ((Finset.single_le_sum (fun j _=>abs_nonneg (S j j)) (Finset.mem_univ i)).trans hn)
    · intro h
      obtain ⟨_,S,⟨_,hs⟩,rfl⟩:=mem_iUnion.mp h
      exact ⟨S,hs,rfl,rfl⟩
  rw [eqU]
  exact isSigmaCompact_iUnion_of_isCompact _ (fun n=>compact_boundedGraph G hτ n)

theorem compact_configuration_fiber {G : Full ι} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ)
    (H : Matrix ι ι ℝ) : IsCompact (configurationFiber G τ H) := by
  let b:=max (configurationBound G τ) (∑i,|H i i|)
  let K:=boundedGraph G τ b
  have he : configurationFiber G τ H=Prod.snd '' (K∩{z | z.1=H}) := by
    ext P
    constructor
    · rintro ⟨S,hs,hd,rfl⟩
      refine ⟨extract S,⟨⟨S,⟨?_,hs⟩,rfl⟩,hd⟩,rfl⟩
      rintro (_|i)
      · exact (configuration_cap hG hτ hs).trans (le_max_left ..)
      · have hh : S (some i) (some i)=H i i:=congrArg (fun Z : Matrix ι ι ℝ=>Z i i) hd
        rw [hh]
        exact (le_abs_self _).trans ((Finset.single_le_sum (fun j _=>abs_nonneg (H j j)) (Finset.mem_univ i)).trans (le_max_right ..))
    · rintro ⟨v,⟨⟨S,⟨_,hs⟩,rfl⟩,he⟩,rfl⟩
      exact ⟨S,hs,he,rfl⟩
  rw [he]
  exact ((compact_boundedGraph G hτ b).inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

theorem configuration_selector {G : Full ι} (hG : G.PosDef) {τ ε : ℝ} (hτ : 0<τ) (hε : 0<ε) :
    ∃ (w : Matrix ι ι ℝ→(ι→ℝ)) (R : Matrix ι ι ℝ→ℝ), Measurable w ∧ Measurable R ∧
      (∀H,0≤R H) ∧ (∀H P,P∈configurationFiber G τ H→Fiber.loss H P (w H)≤R H) ∧
      ∀H,(configurationFiber G τ H).Nonempty → R H≤max 0 (sSup (Fiber.value H '' configurationFiber G τ H))+ε := by
  obtain ⟨w,R,hw,hr,h0,hc,hu⟩:=Fiber.measurable_minimax _ (compact_configuration_fiber hG hτ)
    (configuration_graph G hτ) (fun _=>configuration_pd) hε
  refine ⟨w,R,hw,hr,h0,hc,fun H hn=>?_⟩
  simpa only [(convex_configuration_fiber G hτ H).convexHull_eq] using hu H hn

end
end ConfidenceBalls.MultiFace
