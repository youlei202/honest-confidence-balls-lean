module

public import ConfidenceBalls.RawRegistryRadiusOrder
public import ConfidenceBalls.RawRegistryLevel

/-! Scale comparisons and covariance ordering of the closed nested
profile. The comparison follows from simulation of the actual Gaussian
experiments and their minimax limits. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

theorem scalar_shape_shell (d : ℕ) {N a : ℝ} (hN : 0<N) (ha : 0<a) (L : ℝ) (i : Fin 2) (b : ℝ) :
    rawShell d N L i b=rawShell d (N/a) L i (b/a) := by
  unfold rawShell
  have he : N⁻¹*b=(N/a)⁻¹*(b/a):=by field_simp
  simp only [spike,smul_smul,he]

theorem scalar_shape_prefix (d : ℕ) {N a : ℝ} (hN : 0<N) (ha : 0<a) (L : ℝ) (i : Fin 2) (b : ℝ) :
    rawPrefix d N L i b=rawPrefix d (N/a) L i (b/a) := by
  rw [raw_prefix_eq _ hN,raw_prefix_eq _ (div_pos hN ha)]
  congr 1;field_simp

theorem scalar_shape_sphere (d : ℕ) {N a : ℝ} (hN : 0<N) (ha : 0<a) (L : ℝ) (Γ : Full (Fin 2)) (i j : Fin 2) (b : ℝ) :
    rawSquared d N L (a•Γ) i j b=a*rawSquared d (N/a) L Γ i j (b/a) := by
  unfold rawSquared
  rw [smul_smul,show N⁻¹*a=(N/a)⁻¹ by field_simp,scalar_shape_shell d hN ha]
  rw [← mul_div_assoc,← mul_assoc,show a*(N/a)=N by field_simp]

theorem scalar_shape_nested (d : ℕ) {N a : ℝ} (hN : 0<N) (ha : 0<a) (L : ℝ) (Γ : Full (Fin 2)) (i j : Fin 2) (b : ℝ) :
    rawPrefixSquared d N L (a•Γ) i j b=a*rawPrefixSquared d (N/a) L Γ i j (b/a) := by
  unfold rawPrefixSquared
  rw [smul_smul,show N⁻¹*a=(N/a)⁻¹ by field_simp,scalar_shape_prefix d hN ha]
  rw [← mul_div_assoc,← mul_assoc,show a*(N/a)=N by field_simp]

def designDimension (n : ℕ):=n+1
def designLevel (τ : ℝ) (n : ℕ):=(designDimension n:ℝ)/τ

theorem design_level {τ : ℝ} (hτ : 0<τ) :
    Tendsto (designLevel τ) atTop atTop ∧ Tendsto (fun n=>(designDimension n:ℝ)/designLevel τ n) atTop (𝓝 τ) := by
  have hx : Tendsto (fun n : ℕ=>(designDimension n:ℝ)) atTop atTop:=by
    simp only [designDimension,Nat.cast_add,Nat.cast_one]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨?_,?_⟩
  · apply tendsto_atTop.mpr;intro z
    exact (hx.eventually_ge_atTop (z*τ)).mono (fun n h=>(le_div_iff₀ hτ).mpr h)
  · apply (tendsto_const_nhds (x:=τ)).congr'
    apply Eventually.of_forall
    intro n
    have hn : (designDimension n:ℝ)≠0:=by dsimp only [designDimension];positivity
    change τ=(designDimension n:ℝ)/((designDimension n:ℝ)/τ)
    field_simp

theorem nested_fixed_limit (d : ℕ→ℕ) (N L : ℕ→ℝ) {τ B : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hN : ∀t,0<N t) {Γ : Full (Fin 2)} (hΓ : Γ.PosDef)
    (i j : Fin 2) (hij : i≠j) (hB : 0≤B) :
    Tendsto (fun t=>rawPrefixSquared (d t) (N t) (L t) Γ i j B) atTop (𝓝 (envelope (diffCov Γ) τ B i j)) := by
  apply Metric.tendsto_nhds.mpr;intro ε hε
  filter_upwards [raw_nested_profile d N L hτ hL hv hN hΓ i j hij (half_pos hε)] with n hn
  rw [Real.dist_eq];exact (hn B hB).trans_lt (half_lt_self hε)

theorem envelope_dominates {Γ S : Full (Fin 2)} (hΓ : Γ.PosDef) (hS : S.PosDef) (horder : (S-Γ).PosSemidef)
    {τ B : ℝ} (hτ : 0<τ) (hB : 0≤B) (i j : Fin 2) (hij : i≠j) :
    envelope (diffCov Γ) τ B i j≤envelope (diffCov S) τ B i j := by
  obtain ⟨hl,hd⟩:=design_level hτ
  apply le_of_tendsto_of_tendsto (nested_fixed_limit designDimension (fun _=>1) (designLevel τ) hτ hl hd (fun _=>one_pos) hΓ i j hij hB)
    (nested_fixed_limit designDimension (fun _=>1) (designLevel τ) hτ hl hd (fun _=>one_pos) hS i j hij hB)
  exact (hl.eventually_gt_atTop 0).mono fun n hn=>raw_nested_order _ one_pos hn.le hΓ.posSemidef horder i j B

theorem envelope_shape {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) {a τ B : ℝ} (ha : 0<a) (hτ : 0<τ) (hB : 0≤B) (i j : Fin 2) (hij : i≠j) :
    envelope (diffCov (a•Γ)) τ B i j=a*envelope (diffCov Γ) τ (B/a) i j := by
  obtain ⟨hl,hd⟩:=design_level hτ
  have hx:=nested_fixed_limit designDimension (fun _=>1) (designLevel τ) hτ hl hd (fun _=>one_pos) (hΓ.smul ha) i j hij hB
  have hy:=(nested_fixed_limit designDimension (fun _=>1/a) (designLevel τ) hτ hl hd (fun _=>one_div_pos.mpr ha) hΓ i j hij (div_nonneg hB ha.le)).const_mul a
  simpa only [scalar_shape_nested _ one_pos ha _ Γ i j B] using tendsto_nhds_unique hx (hy.congr
    (fun n=>(scalar_shape_nested _ one_pos ha _ Γ i j B).symm))

end
end ConfidenceBalls.Raw.Registry
