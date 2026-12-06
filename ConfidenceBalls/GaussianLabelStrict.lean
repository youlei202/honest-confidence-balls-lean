module

public import ConfidenceBalls.GaussianOrbitClosedLower
public import ConfidenceBalls.GaussianFaceStrictLower

/-! A common-law lower bound on a specified nominal orbit under coverage
on a union of reliability faces. It applies to moving Gram matrices of
arbitrary rank and to arbitrary randomized confidence balls. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι η Jd : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η] [Fintype Jd]

set_option maxHeartbeats 550000 in
theorem strict_label_orbit_lower (d : ℕ→ℕ) [∀n,NeZero (d n)] (hd : Tendsto (fun n=>(d n:ℝ)) atTop atTop)
    {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (hF : F.Nonempty)
    (Bs : ℕ→Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hBs : ∀n,(Bs n).PosSemidef) (hb : Tendsto Bs atTop (𝓝 B))
    (hclean : ∀n,empiricalOrbit (Fin (d n)) (Bs n) ⊆ unionClean (Fin (d n)) F)
    (r : ℕ→ℝ) (hr : ∀n,0≤r n) (δ : ℕ→ℝ≥0∞) (hδ : ∀n,0<δ n) (a : ℝ)
    (hbudget : ∀ᶠ n in atTop,δ n≤SingleLower.ee (-a*(d n:ℝ)))
    (hfeas : ∀n, Experiment.feasible (model (σ := Fin (d n)) G) Prod.fst (coverage F)
      (Prod.snd ⁻¹' empiricalOrbit (Fin (d n)) (Bs n)) (ENNReal.ofReal (r n)) (δ n))
    {H T₀ : Matrix ι ι ℝ} (hT₀ : T₀.PosDef) (Y M : Matrix η ι ℝ) (hM : Mᵀ*M=B)
    (hy : Yᵀ*Y+T₀=H) (hcost : divergence (diag G) T₀+factorTrace (diag G) (Y-M) 1/2<a)
    (Ds : Jd→Full ι) (Fj : Jd→Finset ι) (hfam : ∀j,Fj j∈F)
    (hjoint : ∀j,strictFace (incl (Fj j)) G a (Ds j)) (he : ∀j,diag (Ds j)=H)
    (p : Jd→ℝ) (hp : ∀j,0≤p j) (h1 : ∑j,p j=1) {c : ℝ} (hc : ∀ᶠ n in atTop,r n^2≤(d n:ℝ)*c) :
    Fiber.value H (∑j,p j • pt (Ds j))≤c := by
  let U (n : ℕ) := unionClean (Fin (d n)) F
  let N (n : ℕ) := empiricalOrbit (Fin (d n)) (Bs n)
  obtain ⟨A₀,h₀⟩:=hF
  have hu n : (U n).Nonempty := ⟨0,A₀,h₀,fun _ _ _=>rfl⟩
  have hn n : N n⊆U n := hclean n
  have hfe n := anchor_feasible hG.posSemidef (U n) (N n) (hfeas n)
  have hH : H.PosDef := by
    rw [← hy,add_comm]
    exact hT₀.add_posSemidef (by simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Y)
  obtain ⟨ms,hm,hlim⟩:=lift_bias_factors M hM Bs hBs hb
  let Y':=OrbitPadding.stack Y (0 : Matrix ι ι ℝ)
  let M':=OrbitPadding.stack M (0 : Matrix ι ι ℝ)
  have hY : (Y')ᵀ*Y'+T₀=H := by rw [paddedGram];exact hy
  have hD : divergence (diag G) T₀+factorTrace (diag G) (Y'-M') 1/2<a := by rw [padded_trace];exact hcost
  let v (j : Jd) := Fiber.value H (pt (Ds j))
  let V (j : Jd) := residualBlock (v j)
  let w (j : Jd) := H⁻¹ *ᵥ (pt (Ds j)).2
  have hDS j := (strict_posDef _ (hjoint j)).posSemidef
  have hV j : (V j).PosSemidef := residual_psd_at_gram (hDS j) hH (he j)
  have hR j : regressionCov (V j) H (regressionWeight (w j))=pullStudy (Ds j) :=
    regression_at_gram (hDS j) hH (he j)
  choose T hT hST hC using hjoint
  let A (j : Jd) := faceRead (incl (Fj j))
  have hs j : (regressionCov (V j) H (regressionWeight (w j))-pullStudy (T j)).PosSemidef := by
    rw [hR]
    exact (hST j).submatrix _
  have hA j : (A j*pullStudy G*(A j)ᵀ).PosDef := by
    dsimp only [A]
    rw [faceRead_block]
    exact hG.submatrix (incl_injective _)
  have hcost' j : divergence (pullStudy G) (pullStudy (T j))+((A j*pullStudy G*(A j)ᵀ)⁻¹*
      (A j*(regressionCov (V j) H (regressionWeight (w j))-pullStudy (T j))*(A j)ᵀ)).trace/2<a := by
    dsimp only [A]
    rw [hR,show pullStudy (Ds j)-pullStudy (T j)=pullStudy (Ds j-T j) from rfl,faceRead_block,faceRead_block]
    have heq : divergence (pullStudy G) (pullStudy (T j))=divergence G (T j) := divergence_relabel hG (hT j) (studyIndex ι)
    rw [heq]
    exact hC j
  have halt j n (m : Matrix (Fin (d n)) (Col ι) ℝ) (hm : m*(A j)ᵀ=0) :
      atAnchor m ∧ Matrix.of (columns Sum.inr m)∈U n := by
    have hh := (faceRead_zero (incl (Fj j)) m).mp hm
    exact ⟨fun i=>hh i none,Fj j,hfam j,fun i t ht=>hh i (some ⟨t,ht⟩)⟩
  have hh := honest_orbit_lower d hd (hG.submatrix (studyIndex ι).injective) U N hu hn r hr δ hδ a hbudget hfe
    hH.posSemidef hT₀ Y' M' ms hlim hY hD (fun n _ h=>h.trans (hm n)) V hV w (fun j=>pullStudy (T j))
    (fun j=>(hT j).submatrix (studyIndex ι).injective) hs (fun j=>Option (Fj j)) A hA hcost' halt p hp h1 hc
  change separation H p (fun j=>Fiber.value H (pt (Ds j))) (fun j=>H⁻¹ *ᵥ (pt (Ds j)).2)≤c at hh
  rwa [separation_at_gram hH] at hh


end
end ConfidenceBalls.MultiFace
