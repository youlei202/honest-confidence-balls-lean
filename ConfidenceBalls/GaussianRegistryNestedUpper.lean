module

public import ConfidenceBalls.GaussianRegistryNestedGeometry

/-! A common sequence of confidence balls with the closed finite-shell
upper bounds and the reliable-pair bound at infinity attains the running
supremum uniformly over every nonnegative nested bound. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

def prefixShell (d : ℕ) (L : ℝ) (i : Fin 2) (B : ℝ) : Set (State (Fin d) (Fin 2)) :=
  {t | ∃b∈Icc 0 B,t∈exactShell d L i b}

theorem envelope_mono {G : Full (Fin 2)} (hG : G.PosDef) {τ B C : ℝ} (hτ : 0<τ) (hB : 0≤B) (hBC : B≤C) (i j : Fin 2) :
    envelope G τ B i j≤envelope G τ C i j := by
  apply csSup_le
  · exact ⟨_,0,⟨le_rfl,hB⟩,rfl⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact point_le_envelope hG hτ hb.1 (hb.2.trans hBC) i j

theorem finite_envelope_lower {G : Full (Fin 2)} (hG : G.PosDef) {τ B : ℝ} (hτ : 0<τ) (i j : Fin 2) (hij : i≠j)
    (b : ℕ→ℝ) (hn : ∀n,0≤b n) (hb : Tendsto b atTop (𝓝 B)) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,closedCurve G τ B i j-ε≤envelope G τ (b n) i j := by
  have hB : 0≤B:=le_of_tendsto_of_tendsto' tendsto_const_nhds hb hn
  obtain ⟨a,ha,hs,_,hc⟩:=regular_below hG hτ hB i j hij (sub_lt_self _ hε)
  have he : ∀ᶠ n in atTop,a≤b n:=by
    rcases hs with rfl|hs
    · exact Eventually.of_forall hn
    · exact (hb.eventually (lt_mem_nhds hs)).mono (fun _ hh=>hh.le)
  exact he.mono fun n hh=>hc.le.trans (point_le_envelope hG hτ ha hh i j)

theorem spheres_to_prefix (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2) (hij : i≠j) (K : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (E (Fin (d n))))
    (hwidth : ∀ (b : ℕ→ℝ), (∀n,0≤b n) → ∀W : ℝ,
      ((∃B : ℝ,Tendsto b atTop (𝓝 B) ∧ W=closedCurve G τ B i j) ∨ (Tendsto b atTop atTop ∧ W=Revealed.pairBound G τ i)) →
      ∀ε>0, ∀ᶠ n in atTop, Experiment.valid (model G) Prod.fst (K n) (exactShell (d n) (L n) i (b n))
        (ENNReal.ofReal (√(L n*(W+ε)))) (SingleLower.ee (-L n))) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀B≥0,Experiment.valid (model G) Prod.fst (K n) (prefixShell (d n) (L n) i B)
      (ENNReal.ofReal (√(L n*(envelope G τ B i j+ε)))) (SingleLower.ee (-L n)) := by
  let valid (n : ℕ) (b W : ℝ):=Experiment.valid (model G) Prod.fst (K n) (exactShell (d n) (L n) i b)
    (ENNReal.ofReal (√(L n*W))) (SingleLower.ee (-L n))
  have point : ∀ᶠ n in atTop,∀b≥0,valid n b (envelope G τ b i j+ε) := by
    by_contra! h
    obtain ⟨φ,hφ,hp⟩:=extraction_of_frequently_atTop h
    choose b hb hfail using hp
    obtain ⟨ψ,hψ,hconv⟩:=nonnegative_subsequence b hb
    let x:=b ∘ ψ
    let ns:=φ ∘ ψ
    have hns : StrictMono ns:=hφ.comp hψ
    have hx n : 0≤x n:=hb _
    have reduction : ∃(W : ℝ) (z : ℕ→ℝ), (∀n,0≤z n) ∧
        ((∃B : ℝ,Tendsto z atTop (𝓝 B) ∧ W=closedCurve G τ B i j) ∨ (Tendsto z atTop atTop ∧ W=Revealed.pairBound G τ i)) ∧
        (∀n,z (ns n)=x n) ∧ ∀ᶠ n in atTop,W-ε/2≤envelope G τ (x n) i j := by
      rcases hconv with ⟨B,hB,hb'⟩|hinf
      · obtain ⟨z,hz,hval,hr⟩:=fill_sequence ns hns x (fun _=>B) hb' tendsto_const_nhds
        refine ⟨_,z,?_,Or.inl ⟨B,hz,rfl⟩,hval,finite_envelope_lower hG hτ i j hij x hx hb' (half_pos hε)⟩
        intro n;rcases hr n with ⟨m,he⟩|⟨m,he⟩;exact he ▸ hx m;exact he ▸ hB
      · obtain ⟨z,hz,hval,hr⟩:=fill_sequence ns hns x (fun n=>(n:ℝ)) hinf tendsto_natCast_atTop_atTop
        refine ⟨_,z,?_,Or.inr ⟨hz,rfl⟩,hval,?_⟩
        · intro n;rcases hr n with ⟨m,he⟩|⟨m,he⟩;exact he ▸ hx m;exact he ▸ Nat.cast_nonneg m
        · have hv':=closed_at_infinity d L x hτ hL hv hG i j hij hx hinf
          exact (hv'.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).mono (fun n hn=>hn.le.trans (point_le_envelope hG hτ (hx n) le_rfl i j))
    obtain ⟨W,z,hz,hreg,he,hbudget⟩:=reduction
    have hu:=hns.tendsto_atTop.eventually (hwidth z hz W hreg (ε/2) (half_pos hε))
    obtain ⟨n,hs,hb',hl⟩:=(hu.and (hbudget.and (hns.tendsto_atTop.eventually (hL.eventually_gt_atTop 0)))).exists
    rw [he n] at hs
    apply hfail (ψ n)
    change W-ε/2≤envelope G τ (b (ψ n)) i j at hb'
    exact Experiment.valid_mono hs subset_rfl (ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hl.le)))
  filter_upwards [point,hL.eventually_gt_atTop 0] with n hn hl
  intro B _ t ht
  obtain ⟨b,hb,hs⟩:=ht
  have hw:=Experiment.valid_mono (hn b hb.1) (Subset.rfl) (ENNReal.ofReal_le_ofReal
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add (envelope_mono hG hτ hb.1 hb.2 i j) (le_refl ε)) hl.le)))
  exact hw t hs

end
end ConfidenceBalls.Contact
