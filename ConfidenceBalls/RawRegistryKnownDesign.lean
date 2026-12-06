module

public import ConfidenceBalls.RawRegistryOrdinaryIID

/-! Known-label exact widths under covariance order. All comparisons
are obtained by simulation of the actual Gaussian observations. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def oracleSquared (d : ℕ) (N L : ℝ) (Γ : Full (Fin 2)) (i : Fin 2) (b : ℝ) :=
  N*(Experiment.radius (original (N⁻¹•Γ)) Prod.fst (coverage {freeFace i}) (rawShell d N L i b) (SingleLower.ee (-L))).toReal^2/L

theorem oracle_squared (d : ℕ) {N : ℝ} (hN : 0<N) (L : ℝ) {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i : Fin 2) (b : ℝ) :
    oracleSquared d N L Γ i b=labelSquared d L (diffCov Γ) {freeFace i} i b := by
  have hG : (diffCov Γ).PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  have hh:=scale_label_radius d hG.posSemidef (sqrt_pos.mpr (inv_pos.mpr hN)) {freeFace i} (freeFace i) L (spike b (registry i))
  rw [sq_sqrt (inv_nonneg.mpr hN.le)] at hh
  rw [oracleSquared,radius_raw (hΓ.posSemidef.smul (inv_nonneg.mpr hN.le)),diff_precision Γ hN,sq_sqrt (inv_nonneg.mpr hN.le)]
  change N*(labelRadius d L (N⁻¹•diffCov Γ) {freeFace i} (freeFace i) (N⁻¹•spike b (registry i))).toReal^2/L=_
  rw [hh,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sqrt_nonneg _),mul_pow,sq_sqrt (inv_nonneg.mpr hN.le),mul_inv_cancel_left₀ hN.ne']
  rfl

theorem oracle_shape (d : ℕ) {N a : ℝ} (hN : 0<N) (ha : 0<a) (L : ℝ) (Γ : Full (Fin 2)) (i : Fin 2) (b : ℝ) :
    oracleSquared d N L (a•Γ) i b=a*oracleSquared d (N/a) L Γ i (b/a) := by
  unfold oracleSquared
  rw [smul_smul,show N⁻¹*a=(N/a)⁻¹ by field_simp,scalar_shape_shell d hN ha]
  rw [← mul_div_assoc,← mul_assoc,show a*(N/a)=N by field_simp]

theorem oracle_limit (d : ℕ→ℕ) (N L : ℕ→ℝ) {τ B : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hN : ∀n,0<N n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i : Fin 2) (hB : 0≤B) :
    Tendsto (fun n=>oracleSquared (d n) (N n) (L n) Γ i B) atTop (𝓝 (oneProgram (diffCov Γ) τ B i)) := by
  simp only [oracle_squared _ (hN _) _ hΓ]
  exact limit_known_label d L _ hτ hL hv (congruence_posDef hΓ (delta_injective (ι:=Fin 2))) i (fun _=>hB) tendsto_const_nhds

theorem oracle_design_lower {Γ P : Full (Fin 2)} (hΓ : Γ.PosDef) (hP : P.PosDef) {a τ b : ℝ} (ha : 0<a)
    (horder : (P-a•Γ).PosSemidef) (hτ : 0<τ) (hb : 0≤b) (i : Fin 2) :
    a*oneProgram (diffCov Γ) τ (b/a) i≤oneProgram (diffCov P) τ b i := by
  obtain ⟨hl,hd⟩:=design_level hτ
  have low:=(oracle_limit designDimension (fun _=>1/a) (designLevel τ) hτ hl hd (fun _=>one_div_pos.mpr ha) hΓ i (div_nonneg hb ha.le)).const_mul a
  apply le_of_tendsto_of_tendsto low (oracle_limit designDimension (fun _=>1) (designLevel τ) hτ hl hd (fun _=>one_pos) hP i hb)
  filter_upwards [hl.eventually_gt_atTop 0] with n hn
  change a*oracleSquared _ _ _ _ _ _≤_
  rw [← oracle_shape _ one_pos ha]
  apply normalized_order _ one_pos.le hn.le _ _ _ _ (ENNReal.ofReal_pos.mpr (exp_pos _))
  · simpa only [inv_one,one_smul] using (hΓ.smul ha).posSemidef
  · simpa only [inv_one,one_smul] using horder

theorem oracle_program_mono {G : Full (Fin 2)} (hG : G.PosDef) {τ b c : ℝ} (hτ : 0<τ) (hb : 0≤b) (hc : b≤c) (i : Fin 2) :
    oneProgram G τ b i≤oneProgram G τ c i := by
  obtain ⟨hl,hd⟩:=design_level hτ
  rw [← Revealed.finite_value designDimension (designLevel τ) hτ hl hd hG i hb,
    ← Revealed.finite_value designDimension (designLevel τ) hτ hl hd hG i (hb.trans hc)]
  apply configuration_mono (Revealed.reduced_positive hG i) hτ
  have he : oneGram (c/(Revealed.freeScale G i)^2)-oneGram (b/(Revealed.freeScale G i)^2)=
      diagonal (fun _ : Unit=>c/(Revealed.freeScale G i)^2-b/(Revealed.freeScale G i)^2):=by ext x y;cases x;cases y;simp [oneGram]
  rw [he]
  exact Matrix.PosSemidef.diagonal (fun _=>sub_nonneg.mpr (div_le_div_of_nonneg_right hc (sq_nonneg _)))

theorem oracle_program_cap {G : Full (Fin 2)} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (i : Fin 2) :
    0≤oneProgram G τ b i ∧ oneProgram G τ b i≤Revealed.pairBound G τ i := by
  obtain ⟨hl,hd⟩:=design_level hτ
  rw [← Revealed.finite_value designDimension (designLevel τ) hτ hl hd hG i hb]
  exact ⟨configuration_nonneg (Revealed.reduced_positive hG i) hτ _,Revealed.scalar_cap hG i hτ _⟩

end
end ConfidenceBalls.Raw.Registry
