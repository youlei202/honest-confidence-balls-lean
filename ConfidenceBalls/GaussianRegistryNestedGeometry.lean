module

public import ConfidenceBalls.GaussianRegistryTheorem

/-! Running suprema of the closed label game and regular radii strictly
below a shell bound. Radial interpolation makes the closed contact value
available to every nested adversary including those at the contact bound. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

def envelope (G : Full (Fin 2)) (τ B : ℝ) (i j : Fin 2) :=
  sSup ((fun b=>closedCurve G τ b i j) '' Icc 0 B)

theorem closed_nonneg {G : Full (Fin 2)} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (i j : Fin 2) :
    0≤closedCurve G τ b i j := by
  rw [closedCurve,← two_value_formula (0:FactorIndex) hG hτ hb i j]
  exact label_nonneg hG _ _ hτ _

theorem closed_bounded {G : Full (Fin 2)} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (i j : Fin 2) :
    closedCurve G τ b i j≤configurationBound G τ := by
  rw [closedCurve,← two_value_formula (0:FactorIndex) hG hτ hb i j]
  exact csSup_le (insert_nonempty ..) (label_values_bound hG _ _ hτ _)

theorem point_le_envelope {G : Full (Fin 2)} (hG : G.PosDef) {τ B b : ℝ} (hτ : 0<τ) (hb : 0≤b) (h : b≤B) (i j : Fin 2) :
    closedCurve G τ b i j≤envelope G τ B i j := by
  apply le_csSup (a:=closedCurve G τ b i j) (s:=(fun x=>closedCurve G τ x i j) '' Icc 0 B) _ ⟨b,⟨hb,h⟩,rfl⟩
  exact ⟨configurationBound G τ,by rintro _ ⟨x,hx,rfl⟩;exact closed_bounded hG hτ hx.1 i j⟩

theorem regular_below {G : Full (Fin 2)} (hG : G.PosDef) {τ B c : ℝ} (hτ : 0<τ) (hB : 0≤B)
    (i j : Fin 2) (hij : i≠j) (h : c<closedCurve G τ B i j) :
    ∃a : ℝ,0≤a ∧ (a=0 ∨ a<B) ∧ a≠squaredContact τ (MultiFace.diag G) i j ∧ c<closedCurve G τ a i j := by
  let T:=squaredContact τ (MultiFace.diag G) i j
  have ht : 0<T:=(paper_contact_geometry (hG.submatrix (Option.some_injective (Fin 2))) hτ i j hij).1
  rcases hB.eq_or_lt with he|hB
  · subst B;exact ⟨0,le_rfl,Or.inl rfl,ht.ne,h⟩
  let a (n : ℕ):=B-B/((n:ℝ)+2)
  have hc : Tendsto (fun n : ℕ=>(n:ℝ)+2) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ha : Tendsto a atTop (𝓝 B):=by simpa only [sub_zero] using (tendsto_const_nhds (x:=B)).sub (tendsto_const_nhds.div_atTop hc)
  have hlt n : a n<B:=sub_lt_self _ (div_pos hB (by positivity))
  have hpos : ∀ᶠ n in atTop,0<a n:=ha.eventually (lt_mem_nhds hB)
  have hne : ∀ᶠ n in atTop,a n≠T:=by
    rcases eq_or_ne B T with rfl|hne
    · exact Eventually.of_forall (fun n=>(hlt n).ne)
    · exact ha.eventually (isOpen_compl_singleton.mem_nhds hne)
  have hleft:=closed_left_limit hG hτ hB (twoFaces i j) i a ha (Eventually.of_forall (fun n=>(hlt n).le))
  rw [two_value_formula (0:FactorIndex) hG hτ hB.le i j] at hleft
  obtain ⟨n,hn,hs,hc'⟩:=(hpos.and (hne.and (hleft.eventually (lt_mem_nhds h)))).exists
  refine ⟨a n,hn.le,Or.inr (hlt n),hs,?_⟩
  rwa [two_value_formula (0:FactorIndex) hG hτ hn.le i j] at hc'

theorem upper_closed_at {G : Full (Fin 2)} (hG : G.PosDef) {τ B : ℝ} (hτ : 0<τ)
    (i j : Fin 2) (b : ℕ→ℝ) (hn : ∀n,0≤b n) (hb : Tendsto b atTop (𝓝 B)) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,closedCurve G τ (b n) i j≤closedCurve G τ B i j+ε := by
  have hB : 0≤B:=le_of_tendsto_of_tendsto' tendsto_const_nhds hb hn
  have hs : Tendsto (fun n=>spike (b n) (registry i)) atTop (𝓝 (spike B (registry i))):=hb.smul_const _
  have hh:=upper_near_label (η:=FactorIndex) hG (twoFaces i j) (freeFace i) hτ _ hs hε
  simpa only [two_value_formula (0:FactorIndex) hG hτ (hn _) i j,two_value_formula (0:FactorIndex) hG hτ hB i j,closedCurve] using hh

theorem closed_at_infinity (d : ℕ→ℕ) (L b : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2) (hij : i≠j) (hn : ∀n,0≤b n) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n=>closedCurve G τ (b n) i j) atTop (𝓝 (Revealed.pairBound G τ i)) := by
  apply (Revealed.scalar_revealed_limit hG i hτ b hb).congr'
  filter_upwards [hb.eventually_gt_atTop (squaredContact τ (MultiFace.diag G) i j)] with n hh
  have eq:=regular_value hG hτ (hn n) i j hij hh.ne'
  rw [ite_eq_right hh.not_gt,two_value_formula (0:FactorIndex) hG hτ (hn n) i j] at eq
  exact (Revealed.finite_value d L hτ hL hv hG i (hn n)).trans eq.symm

theorem nonnegative_subsequence (b : ℕ→ℝ) (hb : ∀n,0≤b n) :
    ∃ φ : ℕ→ℕ, StrictMono φ ∧ ((∃ B : ℝ,0≤B ∧ Tendsto (b ∘ φ) atTop (𝓝 B)) ∨ Tendsto (b ∘ φ) atTop atTop) := by
  by_cases hh : Tendsto b atTop atTop
  · exact ⟨id,strictMono_id,Or.inr hh⟩
  rw [tendsto_atTop] at hh
  push Not at hh
  obtain ⟨C,hC⟩:=hh
  obtain ⟨φ,hφ,hp⟩:=extraction_of_frequently_atTop hC
  have hx n : (b ∘ φ) n∈Icc 0 C:=⟨hb _,(hp n).le⟩
  obtain ⟨B,hB,ψ,hψ,hconv⟩:=isCompact_Icc.tendsto_subseq hx
  exact ⟨φ ∘ ψ,hφ.comp hψ,Or.inl ⟨B,hB.1,hconv⟩⟩

theorem fill_sequence {X : Type*} (φ : ℕ→ℕ) (hφ : StrictMono φ) (x y : ℕ→X) {l : Filter X}
    (hx : Tendsto x atTop l) (hy : Tendsto y atTop l) :
    ∃z : ℕ→X, Tendsto z atTop l ∧ (∀n,z (φ n)=x n) ∧ (∀n,z n∈range x ∨ z n∈range y) := by
  classical
  let z n:=if h:n∈range φ then x (Classical.choose h) else y n
  refine ⟨z,?_,?_,?_⟩
  · apply tendsto_def.mpr
    intro A hA
    obtain ⟨n,hn⟩:=eventually_atTop.mp (hx.eventually hA)
    obtain ⟨m,hm⟩:=eventually_atTop.mp (hy.eventually hA)
    apply eventually_atTop.mpr
    refine ⟨max (φ n) m,?_⟩
    intro k hk;dsimp only [z];split_ifs with h
    · apply hn;apply hφ.le_iff_le.mp
      rw [Classical.choose_spec h];exact (le_max_left ..).trans hk
    · exact hm _ ((le_max_right ..).trans hk)
  · intro n
    have hr : φ n∈range φ:=mem_range_self n
    rw [show z (φ n)=x (Classical.choose hr) from dite_eq_left hr,hφ.injective (Classical.choose_spec hr)]
  · intro n;dsimp only [z];split_ifs
    · exact Or.inl (mem_range_self _)
    · exact Or.inr (mem_range_self _)

end
end ConfidenceBalls.Contact
