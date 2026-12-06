module

public import ConfidenceBalls.GaussianCommonSeparation

/-! Statistical lower bound at a strictly feasible common diagnostic.
Both the nominal exact-orbit restriction and every competing reliability
face enter through the actual shifted Gaussian observation laws. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter MeasureTheory ProbabilityTheory TraceGaussian TraceExperiment LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η]

abbrev Col (κ : Type*) := Unit ⊕ κ

omit [DecidableEq κ] in
private theorem reduce_residuals (H : Matrix κ κ ℝ) (p v : ι→ℝ) (w : ι→κ→ℝ) (h1 : ∑j,p j=1) (e : ℝ) :
    separation H p (fun j=>v j-e) w=separation H p v w-e := by
  have he (j : ι) : p j*(Gram.loss H (w j)+(v j-e))=p j*(Gram.loss H (w j)+v j)-p j*e := by ring
  simp only [separation,he,Finset.sum_sub_distrib,← Finset.sum_mul,h1,one_mul]
  ring

set_option maxHeartbeats 450000 in
theorem honest_orbit_lower (d : ℕ→ℕ) [∀ n,NeZero (d n)] (hd : Tendsto (fun n => (d n:ℝ)) atTop atTop)
    {G : Matrix (Col κ) (Col κ) ℝ} (hG : G.PosDef)
    (U N : (n : ℕ) → Set (Matrix (Fin (d n)) κ ℝ)) (hU : ∀n,(U n).Nonempty) (hN : ∀n,N n⊆U n)
    (r : ℕ→ℝ) (hr : ∀n,0≤r n) (δ : ℕ→ℝ≥0∞) (hδ : ∀n,0<δ n) (a : ℝ)
    (hbudget : ∀ᶠ n in atTop,δ n≤SingleLower.ee (-a*(d n:ℝ)))
    (hfeas : ∀n, Experiment.feasible (fun s : E (Fin (d n)) × Matrix (Fin (d n)) κ ℝ => anchorLaw G s.1 s.2)
      Prod.fst (Prod.snd ⁻¹' U n) (Prod.snd ⁻¹' N n) (ENNReal.ofReal (r n)) (δ n))
    {H T₀ : Matrix κ κ ℝ} (hH : H.PosSemidef) (hT₀ : T₀.PosDef) (Y M : Matrix η κ ℝ)
    (Mseq : ℕ→Matrix η κ ℝ) (hM : Tendsto Mseq atTop (𝓝 M)) (hgram : Yᵀ*Y+T₀=H)
    (hcost₀ : divergence (G.submatrix Sum.inr Sum.inr) T₀+factorTrace (G.submatrix Sum.inr Sum.inr) (Y-M) 1/2<a)
    (hnom : ∀n (b : Matrix (Fin (d n)) κ ℝ), empirical b=(Mseq n)ᵀ*Mseq n → b∈N n)
    (V : ι→Matrix Unit Unit ℝ) (hV : ∀ j,(V j).PosSemidef) (w : ι→κ→ℝ)
    (T : ι→Matrix (Col κ) (Col κ) ℝ) (hT : ∀j,(T j).PosDef)
    (hinc : ∀j,(regressionCov (V j) H (regressionWeight (w j))-T j).PosSemidef)
    (φ : ι→Type*) [∀j,Fintype (φ j)] [∀j,DecidableEq (φ j)]
    (A : (j : ι) → Matrix (φ j) (Col κ) ℝ) (hA : ∀j,(A j*G*(A j)ᵀ).PosDef)
    (hcost : ∀j, divergence G (T j)+((A j*G*(A j)ᵀ)⁻¹*
      (A j*(regressionCov (V j) H (regressionWeight (w j))-T j)*(A j)ᵀ)).trace/2<a)
    (halt : ∀j n (m : Matrix (Fin (d n)) (Col κ) ℝ),m*(A j)ᵀ=0 →
      atAnchor m ∧ Matrix.of (columns Sum.inr m)∈U n)
    (p : ι→ℝ) (hp : ∀ j,0≤p j) (h1 : ∑j,p j=1)
    {c : ℝ} (hc : ∀ᶠ n in atTop,r n^2≤(d n:ℝ)*c) :
    separation H p (fun j=>V j () ()) w≤c := by
  choose k hk hmiss hwide using fun n =>
    anchor_offset hG.posSemidef (U n) (N n) (hU n) (hN n) (hδ n) (hfeas n)
  let _ := hk
  have he : ∀ᶠ n in atTop, 2*δ n+δ n≤3*SingleLower.ee (-a*(d n:ℝ)) := by
    filter_upwards [hbudget] with n hn
    calc
      _ = 3*δ n := by ring
      _ ≤ _ := mul_le_mul' le_rfl hn
  have hD : (G.submatrix (Sum.inr : κ→Col κ) Sum.inr).PosDef := hG.submatrix Sum.inr_injective
  let wide (n : ℕ) (X : Fin (d n)→κ→ℝ) := wideAt (k n) (ENNReal.ofReal (r n)) (Matrix.of X)
  have hw (n : ℕ) : Measurable (wide n) := measurable_wideAt (k n) _
  have hw1 (n : ℕ) (X : Fin (d n)→κ→ℝ) : wide n X≤1 := prob_le_one
  have hw0 := orbit_reference d hd hD hT₀ Y M Mseq hM hcost₀ wide hw hw1 3 (by norm_num) (by
    filter_upwards [he] with n hn
    intro m hm
    exact (hwide n m (hnom n m hm)).trans hn)
  rw [hgram] at hw0
  have hm (j : ι) : Tendsto (fun n => ∫⁻X,failAt (k n) ⊤ (anchorData X)
      ∂rows (Fin (d n)) (regressionCov (V j) H (regressionWeight (w j)))) atTop (𝓝 0) := by
    let f (n : ℕ) (X : Fin (d n)→Col κ→ℝ) := failAt (k n) ⊤ (anchorData X)
    have hf n : Measurable (f n) := (measurable_failAt (k n) _).comp measurable_anchorData
    have hf1 n X : f n X≤1 := prob_le_one
    apply face_reference d hd hG (hT j) (hinc j) (A j) (hA j) (hcost j) f hf hf1 3 (by norm_num)
    filter_upwards [he] with n hn
    intro m hm'
    obtain ⟨h0,ha⟩ := halt j n m hm'
    exact (hmiss n m h0 ha).trans hn
  by_contra! h
  let e := (separation H p (fun j=>V j () ()) w-c)/2
  have he' : 0<e := by dsimp [e];linarith
  have hh := common_separation d hd hH V hV w p (fun j=>V j () ()-e) hp h1
    (fun j=>sub_lt_self _ he') k r hr hc hw0 hm
  rw [reduce_residuals _ _ _ _ h1] at hh
  dsimp only [e] at hh
  linarith

end
end ConfidenceBalls.MultiGaussian
