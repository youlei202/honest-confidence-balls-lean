module

public import ConfidenceBalls.GaussianLabelRank

/-! The two Gaussian labels admit a common strict comparison precisely
below contact. Above contact the closed competitor fiber is empty.
For a revealed label, its own typical orbit is strict at every length. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

variable {η : Type*} [Fintype η] [DecidableEq η]

theorem singleton_fiber {G : Full (Fin 2)} (A : Finset (Fin 2)) {τ : ℝ} {H : Matrix (Fin 2) (Fin 2) ℝ} :
    (unionFiber G {A} τ H).Nonempty ↔ ∃S,jointAccept (incl A) G τ 1 S ∧ MultiFace.diag S=H := by
  constructor
  · rintro ⟨_,J,hJ,S,hs,he,_⟩
    rw [Finset.mem_singleton.mp hJ] at hs
    exact ⟨S,hs,he⟩
  · rintro ⟨S,hs,he⟩
    exact ⟨_,A,Finset.mem_singleton_self _,S,hs,he,rfl⟩

theorem own_reference (a : η) {G : Full (Fin 2)} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (i : Fin 2) :
    ∃K : Matrix (Fin 2) (Fin 2) ℝ, orbitAccept η (MultiFace.diag G) τ 0 K (spike b (registry i)) ∧
      ∃ U,jointAccept (incl (freeFace i)) G τ 0 U ∧ MultiFace.diag U=K := by
  let D:=MultiFace.diag G
  have hn:=typical_rank_orbit a (hG.submatrix (Option.some_injective (Fin 2))) hτ hb (registry i)
  exact ⟨_,hn,extend_slice hG hτ (freeFace i) (spike_clean i b) hn⟩

theorem one_interior (a : η) {G : Full (Fin 2)} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (i : Fin 2) :
    localInterior η G {freeFace i} (freeFace i) τ (spike b (registry i)) := by
  intro _ _ _
  obtain ⟨K,hK,hs⟩:=own_reference a hG hτ hb i
  exact ⟨0,zero_lt_one,K,hK,fun J hJ _=>Finset.mem_singleton.mp hJ ▸ hs⟩

theorem below_interior (a : η) {G : Full (Fin 2)} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b)
    (i j : Fin 2) (hij : i≠j) (hlt : b<squaredContact τ (MultiFace.diag G) i j) :
    localInterior η G (twoFaces i j) (freeFace i) τ (spike b (registry i)) := by
  intro _ _ _
  let D:=MultiFace.diag G
  have hD : D.PosDef:=hG.submatrix (Option.some_injective _)
  let e:=registry i
  let f:=registry j
  have hn : f≠0:=by intro he;have hh:=congrFun he j;simp [f,registry] at hh
  obtain ⟨K,hK,hN,hJ⟩:=((paper_contact_geometry hD hτ i j hij).2.2.2 b hb).1.mpr hlt
  let z:=max (rankRate (Fin 2) τ D e b K) (freeRate (Fin 2) τ D f K)
  have hz : z<1:=max_lt hN hJ
  have hnom : orbitAccept η D τ z K (spike b e):=(rank_accept_canonical a (0:Fin 2) hD hK hτ hb e).mpr (le_max_left ..)
  refine ⟨z,hz,K,hnom,?_⟩
  intro J hfam _
  rcases Finset.mem_insert.mp hfam with rfl|h
  · exact extend_slice hG hτ _ (spike_clean i b) hnom
  · rw [Finset.mem_singleton.mp h]
    exact (slice_projection hG hτ j hK).mpr (le_max_right ..)

theorem no_competitor (a : η) {G : Full (Fin 2)} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b)
    (i j : Fin 2) (hij : i≠j) (hgt : squaredContact τ (MultiFace.diag G) i j<b) {H : Matrix (Fin 2) (Fin 2) ℝ}
    (h : orbitAccept η (MultiFace.diag G) τ 1 H (spike b (registry i))) : unionFiber G {freeFace j} τ H=∅ := by
  let D:=MultiFace.diag G
  have hD : D.PosDef:=hG.submatrix (Option.some_injective _)
  have hH:=nominal_posdef h
  have hN:=(rank_accept_canonical a (0:Fin 2) hD hH hτ hb (registry i)).mp h
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hf
  have hJ:=(slice_projection hG hτ j hH).mp ((singleton_fiber _).mp hf)
  exact hgt.not_ge (((paper_contact_geometry hD hτ i j hij).2.2.2 b hb).2.mp ⟨H,hH,hN,hJ⟩)

theorem above_interior (a : η) {G : Full (Fin 2)} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b)
    (i j : Fin 2) (hij : i≠j) (hgt : squaredContact τ (MultiFace.diag G) i j<b) :
    localInterior η G (twoFaces i j) (freeFace i) τ (spike b (registry i)) := by
  intro H hH _
  obtain ⟨K,hK,hs⟩:=own_reference a hG hτ hb i
  refine ⟨0,zero_lt_one,K,hK,?_⟩
  intro J hJ hnon
  rcases Finset.mem_insert.mp hJ with rfl|h
  · exact hs
  · rw [Finset.mem_singleton.mp h,no_competitor a hG hτ hb i j hij hgt hH] at hnon
    exact hnon.elim (fun _ hx=>hx.elim)

theorem union_two (G : Full (Fin 2)) (i j : Fin 2) (τ : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    unionFiber G (twoFaces i j) τ H=unionFiber G {freeFace i} τ H ∪ unionFiber G {freeFace j} τ H := by
  ext P
  constructor
  · rintro ⟨A,hA,S,hS,he,hp⟩
    rcases Finset.mem_insert.mp hA with rfl|hh
    · exact Or.inl ⟨_,Finset.mem_singleton_self _,S,hS,he,hp⟩
    · exact Or.inr ⟨A,hh,S,hS,he,hp⟩
  · rintro (⟨A,ha,S,hS,he,hp⟩|⟨A,ha,S,hS,he,hp⟩)
    · exact ⟨A,Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp ha)),S,hS,he,hp⟩
    · exact ⟨A,Finset.mem_insert.mpr (Or.inr ha),S,hS,he,hp⟩

theorem above_value (a : η) {G : Full (Fin 2)} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b)
    (i j : Fin 2) (hij : i≠j) (hgt : squaredContact τ (MultiFace.diag G) i j<b) :
    labelValue η G (twoFaces i j) (freeFace i) τ (spike b (registry i))=
      labelValue η G {freeFace i} (freeFace i) τ (spike b (registry i)) := by
  apply congrArg sSup
  apply congrArg (insert 0)
  ext z
  constructor <;> rintro ⟨H,hn,ht,hv⟩ <;> refine ⟨H,hn,ht,?_⟩
  · rwa [union_two,no_competitor a hG hτ hb i j hij hgt hn,union_empty] at hv
  · rwa [union_two,no_competitor a hG hτ hb i j hij hgt hn,union_empty]

end
end ConfidenceBalls.Contact
