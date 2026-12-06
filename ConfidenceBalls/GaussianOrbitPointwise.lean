module

public import ConfidenceBalls.GaussianOrbitUpper

/-! Exact minimax limit at every fixed finite bias Gram, with a matching
lower bound along all sequences converging to it. The upper rule works
simultaneously for all bias Grams. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

theorem white_factor_trace (Y M : Matrix η ι ℝ) :
    factorTrace 1 (Y-M) 1=Orbit.squaredDifference Y M := by
  simp only [factorTrace,inv_one,Matrix.mul_one,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.sub_apply,Orbit.squaredDifference,← sq]
  exact Finset.sum_comm

def configurationRadius (d : ℕ) (L : ℝ) (G : Full ι) (B : Matrix ι ι ℝ) :=
  Experiment.radius (model (σ := Fin d) G) Prod.fst Set.univ (Prod.snd ⁻¹' physicalOrbit (Fin d) L B) (SingleLower.ee (-L))

theorem configuration_radius_lower (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1)
    (Bs : ℕ→Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hBs : ∀n,(Bs n).PosSemidef) (hb : Tendsto Bs atTop (𝓝 B))
    {c : ℝ} (hc : 0≤c) (hz : c<configurationValue G τ B) :
    ∀ᶠ n in atTop, ENNReal.ofReal (√(L n*c))≤configurationRadius (d n) (L n) G (Bs n) := by
  let possible (n : ℕ) := Experiment.feasible (model (σ := Fin (d n)) G) Prod.fst Set.univ
    (Prod.snd ⁻¹' physicalOrbit (Fin (d n)) (L n) (Bs n)) (ENNReal.ofReal (√(L n*c))) (SingleLower.ee (-L n))
  have hd:=SingleLower.dimension_tendsto d L hτ hL hv
  have he : ∀ᶠ n in atTop, ¬possible n := by
    by_contra! h
    obtain ⟨φ,hφ,hp⟩:=extraction_of_frequently_atTop (h.and_eventually
      ((hd.eventually_gt_atTop 0).and (hL.eventually_gt_atTop 0)))
    let _ (n : ℕ) : NeZero ((d ∘ φ) n):=⟨Nat.ne_of_gt (by exact_mod_cast (hp n).2.1)⟩
    apply hz.not_ge
    apply csSup_le (insert_nonempty _ _)
    intro z hval
    rcases mem_insert_iff.mp hval with rfl|⟨S,hj,⟨T,Y,M,hT,hY,hM,hcost⟩,rfl⟩
    · exact hc
    · have hC : wishartCost τ (diag G) T+factorTrace (diag G) (Y-M) 1/2≤1 := by
        rwa [hwhite,white_factor_trace]
      apply closed_configuration_lower (d ∘ φ) (L ∘ φ) hτ (fun n=>(hp n).2.2)
        (hL.comp hφ.tendsto_atTop) (hv.comp hφ.tendsto_atTop) hG (Bs ∘ φ) (fun n=>hBs (φ n))
        (hb.comp hφ.tendsto_atTop) (fun n=>√(L (φ n)*c)) (fun _=>sqrt_nonneg _)
        (fun n=>(hp n).1) hj hT Y M hM hY hC
      exact Eventually.of_forall fun n=>by
        change (√(L (φ n)*c))^2≤c*L (φ n)
        rw [sq_sqrt (mul_nonneg (hp n).2.2.le hc),mul_comm]
  exact he.mono (fun n hn=>SingleLower.radius_ge_of_impossible hn)

theorem configuration_radius_upper (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∀B : Matrix ι ι ℝ,configurationRadius (d n) (L n) G B≤
      ENNReal.ofReal (√(L n*(configurationValue G τ B+ε))) := by
  obtain ⟨k,hk,h⟩:=uniform_configuration_upper d L hτ hL hv hG hwhite
  filter_upwards [h ε hε] with n hn
  exact fun B=>sInf_le ⟨k n,hk n,hn.1,hn.2 B⟩

theorem fixed_configuration_limit (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1) {B : Matrix ι ι ℝ} (hB : B.PosSemidef) :
    Tendsto (fun n=>(configurationRadius (d n) (L n) G B).toReal^2/L n) atTop (𝓝 (configurationValue G τ B)) := by
  let z:=configurationValue G τ B
  let R (n : ℕ):=configurationRadius (d n) (L n) G B
  have hz : 0≤z:=configuration_nonneg hG hτ B
  have hf : ∀ᶠ n in atTop,R n≠⊤:=(configuration_radius_upper d L hτ hL hv hG hwhite zero_lt_one).mono
    fun _ h=>ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h B)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    by_cases h0 : c<0
    · filter_upwards [hL.eventually_gt_atTop 0] with n hn
      exact h0.trans_le (div_nonneg (sq_nonneg _) hn.le)
    obtain ⟨b,hb,hb'⟩:=exists_between hc
    have hb0 : 0≤b:=(le_of_not_gt h0).trans hb.le
    filter_upwards [hL.eventually_gt_atTop 0,hf,configuration_radius_lower d L hτ hL hv hG hwhite
      (fun _=>B) (fun _=>hB) tendsto_const_nhds hb0 hb'] with n hn hfin hlow
    have hh:=ENNReal.toReal_mono hfin hlow
    rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hh
    have hh':=(sq_le_sq₀ (sqrt_nonneg _) ENNReal.toReal_nonneg).mpr hh
    rw [sq_sqrt (mul_nonneg hn.le hb0)] at hh'
    exact hb.trans_le ((le_div_iff₀ hn).mpr (by simpa only [mul_comm b] using hh'))
  · intro c hc
    change z<c at hc
    let ε:=(c-z)/2
    have he : 0<ε:=by dsimp only [ε];linarith
    filter_upwards [hL.eventually_gt_atTop 0,configuration_radius_upper d L hτ hL hv hG hwhite he] with n hn hh
    have hr:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh B)
    rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hr
    have hsq:=(sq_le_sq₀ ENNReal.toReal_nonneg (sqrt_nonneg _)).mpr hr
    rw [sq_sqrt (mul_nonneg hn.le (add_nonneg hz he.le))] at hsq
    have hh' : (R n).toReal^2/L n≤z+ε:=(div_le_iff₀ hn).mpr (by simpa only [mul_comm (z+ε)] using hsq)
    exact hh'.trans_lt (by dsimp only [ε];linarith)

end
end ConfidenceBalls.MultiFace
