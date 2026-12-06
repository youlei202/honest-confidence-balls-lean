module

public import ConfidenceBalls.GaussianLabelClosed
public import ConfidenceBalls.GaussianLabelUpper

/-! Sharp randomized minimax radii on an exact nominal orbit under
several possible reliability labels. The interior condition is only a
condition on the finite-dimensional rate programs at the limiting Gram. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

def labelRadius (d : ℕ) (L : ℝ) (G : Full ι) (F : Finset (Finset ι)) (A : Finset ι) (B : Matrix ι ι ℝ) :=
  Experiment.radius (model (σ:=Fin d) G) Prod.fst (coverage F) (nominal A ∩ Prod.snd ⁻¹' physicalOrbit (Fin d) L B)
    (SingleLower.ee (-L))

def localInterior (η : Type*) [Fintype η] (G : Full ι) (F : Finset (Finset ι)) (A : Finset ι) (τ : ℝ) (B : Matrix ι ι ℝ) : Prop :=
  ∀H,orbitAccept η (diag G) τ 1 H B → (unionFiber G {A} τ H).Nonempty →
    ∃ z<1, ∃ K : Matrix ι ι ℝ, orbitAccept η (diag G) τ z K B ∧
      ∀ J∈F,(unionFiber G {J} τ H).Nonempty→∃U,jointAccept (incl J) G τ z U ∧ diag U=K

omit [Fintype ι] [DecidableEq ι] in
theorem physical_reliable {ρ : Type*} [Fintype ρ] {L : ℝ} (hL : 0<L) (A : Finset ι) {B : Matrix ι ι ℝ}
    (hB : ∀j∈A,B j j=0) {M : Matrix ρ ι ℝ} (hm : M∈physicalOrbit ρ L B) :
    M∈clean ρ A := by
  intro r j hj
  change scaledGram L M=B at hm
  have hh:=congrArg (fun V : Matrix ι ι ℝ=>V j j) hm
  change L⁻¹*scatter (fun s i=>M s i) j j=B j j at hh
  rw [hB j hj,scatter_entry (fun s i=>M s i) j j] at hh
  have hz:= (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hL.ne')
  have hle:=Finset.single_le_sum (f:=fun i=>M i j*M i j) (fun i _=>mul_self_nonneg _) (Finset.mem_univ r)
  rw [hz] at hle;nlinarith [sq_nonneg (M r j)]

omit [Fintype ι] [DecidableEq ι] in
theorem shell_domain {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {L : ℝ} (hL : 0<L) (A : Finset ι) {B : Matrix ι ι ℝ}
    (hB : ∀j∈A,B j j=0) :
    nominal (σ:=ρ) A ∩ Prod.snd ⁻¹' physicalOrbit ρ L B=Prod.snd ⁻¹' physicalOrbit ρ L B :=
  inter_eq_right.mpr (fun _ hs=>physical_reliable hL A hB hs)

theorem label_lower_eventually (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full ι} (hG : G.PosDef)
    (F : Finset (Finset ι)) (A : Finset ι) (hA : A∈F)
    (Bs : ℕ→Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hBs : ∀n,(Bs n).PosSemidef) (hb : Tendsto Bs atTop (𝓝 B))
    (hclean : ∀n j,j∈A→Bs n j j=0) (hint : localInterior η G F A τ B)
    {c : ℝ} (hc : 0≤c) (hz : c<labelValue η G F A τ B) :
    ∀ᶠ n in atTop, ENNReal.ofReal (√(L n*c))≤labelRadius (d n) (L n) G F A (Bs n) := by
  let possible (n : ℕ):=Experiment.feasible (model (σ:=Fin (d n)) G) Prod.fst (coverage F)
    (nominal A ∩ Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) (Bs n))
    (ENNReal.ofReal (√(L n*c))) (SingleLower.ee (-L n))
  have hd:=SingleLower.dimension_tendsto d L hτ hL hv
  have not_possible : ∀ᶠ n in atTop,¬possible n := by
    by_contra! h
    obtain ⟨φ,hφ,hp⟩:=extraction_of_frequently_atTop (h.and_eventually ((hd.eventually_gt_atTop 0).and (hL.eventually_gt_atTop 0)))
    let _ (n : ℕ) : NeZero ((d ∘ φ) n):=⟨Nat.ne_of_gt (by exact_mod_cast (hp n).2.1)⟩
    apply hz.not_ge
    apply csSup_le (insert_nonempty _ _)
    intro z hval
    rcases mem_insert_iff.mp hval with rfl|⟨H,hnom,htrue,P,hP,rfl⟩
    · exact hc
    obtain ⟨z₀,hz₀,K,hK,hs⟩:=hint H hnom htrue
    obtain ⟨γ,hγ,w,Z,hw,h1,hZ,hp'⟩:=mem_convexHull_iff_exists_fintype.mp hP
    let _:=hγ
    choose Aj hAj S hS he hPt using hZ
    have exists_U j:=hs (Aj j) (hAj j) ⟨_,Aj j,Finset.mem_singleton_self _,S j,hS j,he j,rfl⟩
    choose U hU hUe using exists_U
    have hfe n : Experiment.feasible (model (σ:=Fin (d (φ n))) G) Prod.fst (coverage F)
        (Prod.snd ⁻¹' physicalOrbit (Fin (d (φ n))) (L (φ n)) (Bs (φ n)))
        (ENNReal.ofReal (√(L (φ n)*c))) (SingleLower.ee (-L (φ n))) := by
      have hh:=(hp n).1
      change Experiment.feasible _ _ _ (nominal A ∩ Prod.snd ⁻¹' physicalOrbit _ _ _) _ _ at hh
      rwa [shell_domain (hp n).2.2 A (hclean (φ n))] at hh
    have hden:=label_closed_lower (d ∘ φ) (L ∘ φ) hτ (fun n=>(hp n).2.2) (hL.comp hφ.tendsto_atTop)
      (hv.comp hφ.tendsto_atTop) hG F ⟨A,hA⟩ (Bs ∘ φ) (fun n=>hBs (φ n)) (hb.comp hφ.tendsto_atTop)
      (fun n _ ho=>⟨A,hA,physical_reliable (hp n).2.2 A (hclean (φ n)) ho⟩)
      (fun n=>√(L (φ n)*c)) (fun _=>sqrt_nonneg _) hfe H K hz₀ hnom hK S U Aj hAj hS he hU hUe w hw h1
      (Eventually.of_forall (fun n=>by change (√(L (φ n)*c))^2≤c*L (φ n);rw [sq_sqrt (mul_nonneg (hp n).2.2.le hc),mul_comm]))
    rw [← hp'];simpa only [hPt] using hden
  exact not_possible.mono fun _ h=>SingleLower.radius_ge_of_impossible h

theorem label_radius_limit (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full ι} (hG : G.PosDef)
    (F : Finset (Finset ι)) (A : Finset ι) (hA : A∈F)
    (Bs : ℕ→Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hBs : ∀n,(Bs n).PosSemidef) (hb : Tendsto Bs atTop (𝓝 B))
    (hclean : ∀n j,j∈A→Bs n j j=0) (hint : localInterior (Fin (Fintype.card (Option ι))) G F A τ B) :
    Tendsto (fun n=>(labelRadius (d n) (L n) G F A (Bs n)).toReal^2/L n) atTop
      (𝓝 (labelValue (Fin (Fintype.card (Option ι))) G F A τ B)) := by
  let z:=labelValue (Fin (Fintype.card (Option ι))) G F A τ B
  let R (n : ℕ):=labelRadius (d n) (L n) G F A (Bs n)
  obtain ⟨K,hK,hh,hw⟩:=common_label_upper d L hτ hL hv hG F
  have upper (ε : ℝ) (hε : 0<ε) : ∀ᶠ n in atTop,R n≤ENNReal.ofReal (√(L n*(z+ε))) :=
    (hw A hA Bs B hb ε hε).mono fun n hn=>sInf_le ⟨K n,hK n,hh n,hn⟩
  have hf : ∀ᶠ n in atTop,R n≠⊤:=(upper 1 zero_lt_one).mono fun _ h=>ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hz : 0≤z:=label_nonneg hG F A hτ B
  apply tendsto_order.mpr
  constructor
  · intro c hc
    change c<z at hc
    by_cases h0 : c<0
    · filter_upwards [hL.eventually_gt_atTop 0] with n hl
      exact h0.trans_le (div_nonneg (sq_nonneg _) hl.le)
    obtain ⟨b,hcb,hbz⟩:=exists_between hc
    have hb' : 0≤b:=(le_of_not_gt h0).trans hcb.le
    filter_upwards [hL.eventually_gt_atTop 0,hf,label_lower_eventually d L hτ hL hv hG F A hA Bs hBs hb hclean hint hb' hbz] with n hl hn hu
    have hr:=ENNReal.toReal_mono hn hu
    rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hr
    have hsq:=(sq_le_sq₀ (sqrt_nonneg _) ENNReal.toReal_nonneg).mpr hr
    rw [sq_sqrt (mul_nonneg hl.le hb')] at hsq
    exact hcb.trans_le ((le_div_iff₀ hl).mpr (by simpa only [mul_comm b] using hsq))
  · intro c hc
    change z<c at hc
    let ε:=(c-z)/2
    have hε : 0<ε:=by dsimp only [ε];linarith
    filter_upwards [hL.eventually_gt_atTop 0,upper ε hε] with n hl hu
    have hr:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
    rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hr
    have hsq:=(sq_le_sq₀ ENNReal.toReal_nonneg (sqrt_nonneg _)).mpr hr
    rw [sq_sqrt (mul_nonneg hl.le (add_nonneg hz hε.le))] at hsq
    have hle : (R n).toReal^2/L n≤z+ε:=(div_le_iff₀ hl).mpr (by simpa only [mul_comm (z+ε)] using hsq)
    exact hle.trans_lt (by dsimp only [ε];linarith)

end
end ConfidenceBalls.MultiFace
