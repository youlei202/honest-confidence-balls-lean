module

public import ConfidenceBalls.GaussianOrbitShrink

/-! A single measurable ball uses the full set of diagnostic columns,
regardless of the unknown bias Gram. On the good Gaussian event its
center and its reported radius obey their two bounds simultaneously. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

def orbitEstimate (X : Data σ ι) (w : ι→ℝ) : E σ:=WithLp.toLp 2 (Matrix.of X *ᵥ weights w)

def orbitReport (G : Full ι) (τ v p L : ℝ) (w : Matrix ι ι ℝ→(ι→ℝ)) (R : Matrix ι ι ℝ→ℝ)
    (X : Data σ ι) : E σ × ℝ≥0∞ :=
  let H:=diagnostic G τ v p L X
  (orbitEstimate X (w H),ENNReal.ofReal (√(L*R H/p)))

omit [DecidableEq ι] [DecidableEq σ] in
theorem measurable_orbitReport (G : Full ι) (τ v p L : ℝ) (w : Matrix ι ι ℝ→(ι→ℝ)) (R : Matrix ι ι ℝ→ℝ)
    (hw : Measurable w) (hR : Measurable R) : Measurable (orbitReport (σ := σ) G τ v p L w R) := by
  let H:=diagnostic (σ := σ) G τ v p L
  have hm : Measurable H:=measurable_diagnostic G τ v p L
  have hwn:=hw.comp hm
  have hr:=hR.comp hm
  apply Measurable.prodMk
  · apply (WithLp.measurable_toLp 2 _).comp
    apply Measurable.of_eval;intro r
    change Measurable (fun X : Data σ ι=>∑j,X r j*weights (w (H X)) j)
    apply Finset.measurable_sum;intro j _
    apply Measurable.mul (by fun_prop)
    cases j with
    | none=>exact measurable_const
    | some j=>exact (measurable_pi_apply j).comp hwn
  · change Measurable (fun X : Data σ ι=>ENNReal.ofReal (√(L*R (H X)/p)))
    fun_prop

omit [DecidableEq ι] [DecidableEq σ] in
theorem orbit_shift (G : Full ι) (τ v p L : ℝ) (w : Matrix ι ι ℝ→(ι→ℝ)) (R : Matrix ι ι ℝ→ℝ)
    (θ : E σ) (X : Data σ ι) : orbitReport G τ v p L w R (shift θ X)=
      (θ+(orbitReport G τ v p L w R X).1,(orbitReport G τ v p L w R X).2) := by
  unfold orbitReport;rw [diagnostic_shift]
  refine Prod.ext ?_ rfl
  ext r
  simp [orbitEstimate,Matrix.mulVec,dotProduct,Fintype.sum_option,shift,weights]
  ring

omit [DecidableEq ι] [DecidableEq σ] in
theorem orbit_loss (X : Data σ ι) (w : ι→ℝ) (L : ℝ) :
    Gram.loss (scaledGram L X) (weights w)=L⁻¹*‖orbitEstimate X w‖^2 := by
  rw [scaledGram,scatter_matrix,Gram.loss,Matrix.smul_mulVec,dotProduct_smul,
    smul_eq_mul,← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,EuclideanSpace.real_norm_sq_eq]
  simp [orbitEstimate,dotProduct,pow_two]

omit [DecidableEq σ] in
theorem good_configuration_report {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1)
    {τ v p Q L ε : ℝ} (hτ : 0<τ) (hv : 0<v) (hp : 0<p) (hp1 : p≤1) (hvt : p*v≤τ) (hQ : p*Q≤1) (hL : 0<L)
    (w : Matrix ι ι ℝ→(ι→ℝ)) (R : Matrix ι ι ℝ→ℝ)
    (hcover : ∀H P,P∈configurationFiber G τ H→Fiber.loss H P (w H)≤R H)
    (hwidth : ∀H,(configurationFiber G τ H).Nonempty→R H≤max 0 (sSup (Fiber.value H '' configurationFiber G τ H))+ε)
    (θ : E σ) (X : Data σ ι) {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    (hj : jointAccept (anchorOnly ι) G v Q (scaledGram L X)) (hd : diagnosticAccept v Q (diag (scaledGram L X)) B) :
    let z:=orbitReport G τ v p L w R (shift θ X)
    edist z.1 θ≤z.2 ∧ z.2≤ENNReal.ofReal (√(L*(configurationValue G τ B+ε)/p)) := by
  let S:=scaledGram L X
  let V:=proxy G τ v p S
  let H:=diag V
  have hS : S.PosSemidef:=by
    unfold S scaledGram;rw [scatter_matrix]
    exact (Studies.diagnostic_gram_psd (Matrix.of X)).smul (inv_nonneg.mpr hL.le)
  have hh : V.IsSymm:=(hS.isHermitian.isSymm.smul p).add (hG.isHermitian.isSymm.smul _)
  obtain ⟨hm,hu⟩:=shrink_width hG hwhite hτ hv hp hp1 hvt hQ hj hB hd
  have hw:=(hwidth H ⟨_,hm⟩).trans (add_le_add hu le_rfl)
  have he:=hcover H _ hm
  change Fiber.loss (diag V) (pt V) (w H)≤R H at he
  rw [fiber_loss hh] at he
  have hlow:=(loss_proxy G S hG.posSemidef hvt (weights (w H))).trans he
  change p*Gram.loss (scaledGram L X) (weights (w H))≤R H at hlow
  rw [orbit_loss] at hlow
  rw [orbit_shift]
  dsimp only
  constructor
  · rw [edist_dist,dist_eq_norm,add_sub_cancel_left]
    apply ENNReal.ofReal_le_ofReal
    change ‖orbitEstimate X (w H)‖≤√(L*R H/p)
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ hp).mpr
    have hh':=mul_le_mul_of_nonneg_left hlow hL.le
    calc
      _=L*(p*(L⁻¹*‖orbitEstimate X (w H)‖^2)):=by field_simp
      _≤_:=hh'
  · apply ENNReal.ofReal_le_ofReal
    exact sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw hL.le) hp.le)

end
end ConfidenceBalls.MultiFace
