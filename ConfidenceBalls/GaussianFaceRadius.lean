module

public import ConfidenceBalls.GaussianFaceSharpLower
public import ConfidenceBalls.MultiGaussianFaceEquivalence
public import ConfidenceBalls.SingleLowerCore

/-! Eventual two-sided bounds for the actual minimax radius. The lower
bound uses a subsequence of feasible balls, since the infimum over
randomized rules need not be attained at any finite sample size. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def faceRadius (G : Full ι) (F : Finset (Finset ι)) (J : Finset ι) (d : ℕ) (L : ℝ) :=
  Experiment.radius (model (σ := Fin d) G) Prod.fst (coverage F) (nominal J) (SingleLower.ee (-L))

theorem lower_radius_eventually (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (J : Finset ι) (hJ : ∃A∈F,A⊆J)
    {c cut : ℝ} (hc : 0≤c) (hz : c<sharp G F J τ cut) :
    ∀ᶠ n in atTop, ENNReal.ofReal (√(L n*c))≤faceRadius G F J (d n) (L n) := by
  let possible (n : ℕ) := Experiment.feasible (model (σ := Fin (d n)) G) Prod.fst (coverage F) (nominal J)
    (ENNReal.ofReal (√(L n*c))) (SingleLower.ee (-L n))
  have hd:=SingleLower.dimension_tendsto d L hτ hL hv
  have he : ∀ᶠ n in atTop, ¬possible n := by
    by_contra! h
    have hg : ∃ᶠ n in atTop,possible n ∧ 0<(d n:ℝ) ∧ 0<L n := h.and_eventually
      ((hd.eventually_gt_atTop 0).and (hL.eventually_gt_atTop 0))
    obtain ⟨φ,hφ,hp⟩:=extraction_of_frequently_atTop hg
    let _ (n : ℕ) : NeZero (d (φ n)) := ⟨Nat.ne_of_gt (by exact_mod_cast (hp n).2.1)⟩
    have hh:=feasible_sharp_lower (fun n=>d (φ n)) (L ∘ φ) hτ (hL.comp hφ.tendsto_atTop)
      (hv.comp hφ.tendsto_atTop) hG F J hJ (fun n=>√(L (φ n)*c)) (fun _=>sqrt_nonneg _)
      (fun n=>(hp n).1) hc (Eventually.of_forall (fun n=>by
        change (√(L (φ n)*c))^2≤c*L (φ n)
        rw [sq_sqrt (mul_nonneg (hp n).2.2.le hc),mul_comm])) cut
    exact hz.not_ge hh
  exact he.mono (fun n hn=>SingleLower.radius_ge_of_impossible hn)

theorem tail_dimension (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (b : ℕ) :
    (∀ᶠ n in atTop, b+(d n-b)=d n) ∧ Tendsto (fun n=>((d n-b:ℕ):ℝ)/L n) atTop (𝓝 τ) := by
  have hd := SingleLower.dimension_tendsto d L hτ hL hv
  have hg : ∀ᶠ n in atTop,b≤d n := (hd.eventually_ge_atTop (b:ℝ)).mono fun _ h=>by exact_mod_cast h
  refine ⟨hg.mono (fun n h=>by omega),?_⟩
  have he : Tendsto (fun n=>(b:ℝ)/L n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
  have hz:=hv.sub he
  rw [sub_zero] at hz
  apply hz.congr'
  filter_upwards [hg] with n hn
  rw [Nat.cast_sub hn,sub_div]

theorem upper_radius_eventually (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (J : Finset ι) (hJ : ∃ A∈F,A⊆J)
    {cut : ℝ} (hs : ∀j,safeCut τ (G (some j) (some j)) cut) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, faceRadius G F J (d n) (L n)≤ENNReal.ofReal (√(L n*(sharp G F J τ cut+ε))) := by
  let b:=Fintype.card (Option ι)
  obtain ⟨he,hv'⟩:=tail_dimension d L hτ hL hv b
  obtain ⟨k,hk,h⟩:=paper_faces_upper hG F b le_rfl (fun n=>d n-b) L hτ hL hv' hs
  filter_upwards [he,h ε hε] with n hn hh
  have hf : Experiment.feasible (model (σ := Fin (b+(d n-b))) G) Prod.fst (coverage F) (nominal J)
      (ENNReal.ofReal (√(L n*(sharp G F J τ cut+ε)))) (SingleLower.ee (-L n)) :=
    ⟨k n,hk n,hh.1,hh.2 J hJ⟩
  rw [← hn]
  exact sInf_le hf

end
end ConfidenceBalls.MultiFace
