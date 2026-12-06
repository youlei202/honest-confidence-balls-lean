module

public import ConfidenceBalls.GaussianOrbitLift
public import ConfidenceBalls.GaussianFaceStrictLower

/-! A true exact configuration, including a sequence approaching a singular
Gram, forces the Schur loss at every strictly feasible joint and nominal
diagnostic in the original unrestricted Gaussian experiment. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

def empiricalOrbit (ρ : Type*) [Fintype ρ] (B : Matrix ι ι ℝ) : Set (Matrix ρ ι ℝ) :=
  {M | empirical M=B}

omit [DecidableEq ι] [DecidableEq η] in
theorem paddedGram (X : Matrix η ι ℝ) :
    (OrbitPadding.stack X (0 : Matrix ι ι ℝ))ᵀ*OrbitPadding.stack X (0 : Matrix ι ι ℝ)=Xᵀ*X := by
  have hh : (OrbitPadding.stack X (0 : Matrix ι ι ℝ))ᵀ*OrbitPadding.stack X (0 : Matrix ι ι ℝ)=Xᵀ*X+(0 : Matrix ι ι ℝ)ᵀ*0 := OrbitPadding.stack_gram X (0 : Matrix ι ι ℝ)
  simpa only [Matrix.transpose_zero,Matrix.zero_mul,add_zero] using hh

theorem padded_trace (G : Matrix ι ι ℝ) (Y M : Matrix η ι ℝ) :
    factorTrace G (OrbitPadding.stack Y (0 : Matrix ι ι ℝ)-OrbitPadding.stack M (0 : Matrix ι ι ℝ)) 1 =
      factorTrace G (Y-M) 1 := by
  have he : OrbitPadding.stack Y (0 : Matrix ι ι ℝ)-OrbitPadding.stack M (0 : Matrix ι ι ℝ)=
      OrbitPadding.stack (Y-M) (0 : Matrix ι ι ℝ) := by
    ext i j;cases i with
    | inl i=>rfl
    | inr i=>change (0:ℝ)-0=0;ring
  rw [he]
  let Z:=OrbitPadding.stack (Y-M) (0 : Matrix ι ι ℝ)
  change ((Z*G⁻¹*Zᵀ)*1).trace=(((Y-M)*G⁻¹*(Y-M)ᵀ)*1).trace
  rw [Matrix.mul_one,Matrix.mul_one,Matrix.trace_mul_comm (Z*G⁻¹),Matrix.trace_mul_comm ((Y-M)*G⁻¹),
    ← Matrix.mul_assoc,← Matrix.mul_assoc,paddedGram]

set_option maxHeartbeats 420000 in
theorem strict_configuration_lower (d : ℕ→ℕ) [∀n,NeZero (d n)] (hd : Tendsto (fun n=>(d n:ℝ)) atTop atTop)
    {G : Full ι} (hG : G.PosDef) (Bs : ℕ→Matrix ι ι ℝ) {B : Matrix ι ι ℝ}
    (hBs : ∀n,(Bs n).PosSemidef) (hb : Tendsto Bs atTop (𝓝 B))
    (r : ℕ→ℝ) (hr : ∀n,0≤r n) (δ : ℕ→ℝ≥0∞) (hδ : ∀n,0<δ n) (a : ℝ)
    (hbudget : ∀ᶠ n in atTop,δ n≤SingleLower.ee (-a*(d n:ℝ)))
    (hfeas : ∀n, Experiment.feasible (model (σ := Fin (d n)) G) Prod.fst Set.univ
      (Prod.snd ⁻¹' empiricalOrbit (Fin (d n)) (Bs n)) (ENNReal.ofReal (r n)) (δ n))
    {S : Full ι} (hj : strictFace (fun _ : Unit=>(none : Option ι)) G a S)
    {T₀ : Matrix ι ι ℝ} (hT₀ : T₀.PosDef) (Y M : Matrix η ι ℝ) (hM : Mᵀ*M=B)
    (he : Yᵀ*Y+T₀=diag S) (hdiag : divergence (diag G) T₀+factorTrace (diag G) (Y-M) 1/2<a)
    {c : ℝ} (hc : ∀ᶠ n in atTop,r n^2≤(d n:ℝ)*c) : Fiber.value (diag S) (pt S)≤c := by
  let f : Unit→Option ι:=fun _=>none
  let O (n : ℕ):=empiricalOrbit (Fin (d n)) (Bs n)
  have hfe n:=anchor_feasible hG.posSemidef (Set.univ : Set (Matrix (Fin (d n)) ι ℝ)) (O n)
    (r := ENNReal.ofReal (r n)) (δ := δ n) (hfeas n)
  have hs : S.PosDef:=strict_posDef f hj
  let H:=diag S
  have hH : H.PosDef:=hs.submatrix (Option.some_injective ι)
  let v:=Fiber.value H (pt S)
  let V:=residualBlock v
  let w:=H⁻¹ *ᵥ (pt S).2
  have hV : V.PosSemidef:=residual_psd_at_gram hs.posSemidef hH rfl
  have hR : regressionCov V H (regressionWeight w)=pullStudy S:=regression_at_gram hs.posSemidef hH rfl
  obtain ⟨T,ht,hst,hcost⟩:=hj
  let A:=faceRead f
  have hA : (A*pullStudy G*Aᵀ).PosDef := by rw [show A*pullStudy G*Aᵀ=G.submatrix f f from faceRead_block f G];exact hG.submatrix (fun _ _ _=>Subsingleton.elim ..)
  have hin : (regressionCov V H (regressionWeight w)-pullStudy T).PosSemidef := by
    rw [hR];exact hst.submatrix _
  have hC : divergence (pullStudy G) (pullStudy T)+((A*pullStudy G*Aᵀ)⁻¹*
      (A*(regressionCov V H (regressionWeight w)-pullStudy T)*Aᵀ)).trace/2<a := by
    dsimp only [A]
    rw [hR,show pullStudy S-pullStudy T=pullStudy (S-T) from rfl,faceRead_block,faceRead_block,
      show divergence (pullStudy G) (pullStudy T)=divergence G T from divergence_relabel hG ht (studyIndex ι)]
    exact hcost
  obtain ⟨ms,hm,hlim⟩:=lift_bias_factors M hM Bs hBs hb
  let Y':=OrbitPadding.stack Y (0 : Matrix ι ι ℝ)
  let M':=OrbitPadding.stack M (0 : Matrix ι ι ℝ)
  have hY : (Y')ᵀ*Y'+T₀=H := by rw [paddedGram];exact he
  have hD : divergence (diag G) T₀+factorTrace (diag G) (Y'-M') 1/2<a := by rw [padded_trace];exact hdiag
  have hh:=honest_orbit_lower d hd (hG.submatrix (studyIndex ι).injective) (fun _=>Set.univ) O
    (fun _=>Set.univ_nonempty) (fun _=>Set.subset_univ _) r hr δ hδ a hbudget hfe hH.posSemidef hT₀ Y' M' ms hlim
    hY hD (fun n _ h=>h.trans (hm n)) (fun _ : Unit=>V) (fun _=>hV) (fun _=>w)
    (fun _=>pullStudy T) (fun _=>ht.submatrix (studyIndex ι).injective) (fun _=>hin) (fun _=>Unit)
    (fun _=>A) (fun _=>hA) (fun _=>hC)
    (fun _ _ m hz=>⟨fun i=>(faceRead_zero f m).mp hz i (),Set.mem_univ _⟩)
    (fun _=>1) (fun _=>zero_le_one) (by simp) hc
  change separation H (fun _:Unit=>1) (fun _=>v) (fun _=>w)≤c at hh
  simpa [separation,pooledWeight,v,H] using hh

end
end ConfidenceBalls.MultiFace
