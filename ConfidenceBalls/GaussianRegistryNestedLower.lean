module

public import ConfidenceBalls.GaussianRegistryNestedUpper

/-! A moving nested bias class contains every regular fixed radius
strictly below its limit. At infinity it contains every fixed regular
radius. These inclusions give uniform convergence of the minimax lower
bound over the entire half-line of bounds. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

def prefixRadius (d : ℕ) (L : ℝ) (G : Full (Fin 2)) (i j : Fin 2) (B : ℝ) :=
  Experiment.radius (model G) Prod.fst (coverage (twoFaces i j)) (prefixShell d L i B) (SingleLower.ee (-L))

def prefixSquared (d : ℕ) (L : ℝ) (G : Full (Fin 2)) (i j : Fin 2) (B : ℝ) :=
  (prefixRadius d L G i j B).toReal^2/L

theorem sphere_le_prefix (d : ℕ) (L : ℝ) (G : Full (Fin 2)) (i j : Fin 2) {b B : ℝ} (hb : 0≤b) (hc : b≤B) :
    labelRadius d L G (twoFaces i j) (freeFace i) (spike b (registry i))≤prefixRadius d L G i j B := by
  apply sInf_le_sInf
  rintro r ⟨k,hk,hcov,hw⟩
  exact ⟨k,hk,hcov,Experiment.valid_mono hw (fun t ht=>⟨b,⟨hb,hc⟩,ht⟩) le_rfl⟩

theorem normalized_sphere_le_prefix (d : ℕ) {L : ℝ} (hL : 0≤L) (G : Full (Fin 2)) (i j : Fin 2) {b B : ℝ}
    (hb : 0≤b) (hc : b≤B) (hf : prefixRadius d L G i j B≠⊤) :
    labelSquared d L G (twoFaces i j) i b≤prefixSquared d L G i j B := by
  have hh:=ENNReal.toReal_mono hf (sphere_le_prefix d L G i j hb hc)
  exact div_le_div_of_nonneg_right ((sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mpr hh) hL

theorem regular_limit (d : ℕ→ℕ) (L : ℕ→ℝ) {τ b : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2) (hij : i≠j) (hb : 0≤b) (hoff : b≠squaredContact τ (MultiFace.diag G) i j) :
    Tendsto (fun n=>labelSquared (d n) (L n) G (twoFaces i j) i b) atTop (𝓝 (closedCurve G τ b i j)) := by
  have hh:=paper_label_off_contact d L (fun _=>b) hτ hL hv hG i j hij (fun _=>hb) tendsto_const_nhds hoff
  have he:=(two_value_formula (0:FactorIndex) hG hτ hb i j).symm.trans (regular_value hG hτ hb i j hij hoff)
  change Tendsto _ _ (𝓝 (if b<squaredContact τ (MultiFace.diag G) i j then closedCurve G τ b i j else oneProgram G τ b i)) at hh
  change closedCurve G τ b i j=_ at he
  rwa [← he] at hh

theorem finite_prefix_floor (d : ℕ→ℕ) (L C x : ℕ→ℝ) {τ B c : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef) (i j : Fin 2) (hij : i≠j)
    (hx : ∀n,0≤x n) (hxC : ∀n,x n≤C n) (hb : Tendsto x atTop (𝓝 B)) (hc : c<closedCurve G τ B i j)
    (hfin : ∀ᶠ n in atTop,prefixRadius (d n) (L n) G i j (C n)≠⊤) :
    ∀ᶠ n in atTop,c<prefixSquared (d n) (L n) G i j (C n) := by
  have hB : 0≤B:=le_of_tendsto_of_tendsto' tendsto_const_nhds hb hx
  obtain ⟨a,ha,hs,hoff,hg⟩:=regular_below hG hτ hB i j hij hc
  have hcap : ∀ᶠ n in atTop,a≤x n:=by
    rcases hs with rfl|hs
    · exact Eventually.of_forall hx
    · exact (hb.eventually (lt_mem_nhds hs)).mono (fun _ h=>h.le)
  filter_upwards [hcap,hfin,hL.eventually_gt_atTop 0,(regular_limit d L hτ hL hv hG i j hij ha hoff).eventually (lt_mem_nhds hg)]
    with n hn hf hl hw
  exact hw.trans_le (normalized_sphere_le_prefix (d n) hl.le G i j ha (hn.trans (hxC n)) hf)

theorem almost_envelope {G : Full (Fin 2)} {τ B ε : ℝ} (hB : 0≤B) (hε : 0<ε) (i j : Fin 2) :
    ∃b∈Icc 0 B,envelope G τ B i j-ε<closedCurve G τ b i j := by
  by_contra! h
  have hh : envelope G τ B i j≤envelope G τ B i j-ε:=by
    apply csSup_le
    · exact ⟨_,0,⟨le_rfl,hB⟩,rfl⟩
    · rintro _ ⟨b,hb,rfl⟩
      exact h b hb
  linarith

theorem uniform_prefix_lower (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2) (hij : i≠j) (hf : ∀ᶠ n in atTop,∀B≥0,prefixRadius (d n) (L n) G i j B≠⊤) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀B≥0,envelope G τ B i j-ε≤prefixSquared (d n) (L n) G i j B := by
  by_contra! h
  obtain ⟨φ,hφ,hp⟩:=extraction_of_frequently_atTop h
  choose C hC hfail using hp
  choose x hx hvx using fun n=>almost_envelope (G:=G) (τ:=τ) (hC n) (show 0<ε/4 by linarith) i j
  obtain ⟨ψ,hψ,hconv⟩:=nonnegative_subsequence x (fun n=>(hx n).1)
  let ns:=φ ∘ ψ
  let d':=d ∘ ns
  let L':=L ∘ ns
  let x':=x ∘ ψ
  let C':=C ∘ ψ
  have hns : StrictMono ns:=hφ.comp hψ
  have hL' : Tendsto L' atTop atTop:=hL.comp hns.tendsto_atTop
  have hv' : Tendsto (fun n=>(d' n:ℝ)/L' n) atTop (𝓝 τ):=hv.comp hns.tendsto_atTop
  have hfin : ∀ᶠ n in atTop,prefixRadius (d' n) (L' n) G i j (C' n)≠⊤:=(hns.tendsto_atTop.eventually hf).mono fun n hn=>hn _ (hC _)
  have he : ∃W : ℝ, (∀ᶠ n in atTop,closedCurve G τ (x' n) i j≤W+ε/4) ∧
      ∀ᶠ n in atTop,W-ε/4<prefixSquared (d' n) (L' n) G i j (C' n) := by
    rcases hconv with ⟨B,hB,hb⟩|hinf
    · exact ⟨_,upper_closed_at hG hτ i j x' (fun n=>(hx _).1) hb (by linarith),
        finite_prefix_floor d' L' C' x' hτ hL' hv' hG i j hij (fun n=>(hx _).1) (fun n=>(hx _).2) hb
        (sub_lt_self _ (by linarith)) hfin⟩
    · have hcurve:=closed_at_infinity d' L' x' hτ hL' hv' hG i j hij (fun n=>(hx _).1) hinf
      have hrad:=contact_or_escape d' L' x' hτ hL' hv' hG i j hij (fun n=>(hx _).1) (Or.inr ⟨hinf,rfl⟩)
      refine ⟨Revealed.pairBound G τ i,(hcurve.eventually (gt_mem_nhds (lt_add_of_pos_right _ (show 0<ε/4 by linarith)))).mono (fun _ hn=>hn.le),?_⟩
      filter_upwards [hrad.eventually (lt_mem_nhds (sub_lt_self _ (show 0<ε/4 by linarith))),hfin,hL'.eventually_gt_atTop 0] with n hn hfn hl
      exact hn.trans_le (normalized_sphere_le_prefix (d' n) hl.le G i j (hx (ψ n)).1 (hx _).2 hfn)
  obtain ⟨W,hu,hl⟩:=he
  obtain ⟨n,h₁,h₂⟩:=(hu.and hl).exists
  have h₃ : envelope G τ (C' n) i j-ε/4<closedCurve G τ (x' n) i j:=hvx (ψ n)
  have h₄ : prefixSquared (d' n) (L' n) G i j (C' n)<envelope G τ (C' n) i j-ε:=hfail (ψ n)
  linarith

end
end ConfidenceBalls.Contact
