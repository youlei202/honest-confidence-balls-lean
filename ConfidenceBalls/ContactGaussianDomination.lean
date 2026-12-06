module

public import ConfidenceBalls.ContactGaussianSpectral

/-! A density cap for signed quadratic scores of noncentral Gaussian samples.
The constant is uniform in the entire matrix of row means. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

private theorem product_add_domination {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X→ℝ} {g : Z→ℝ} (hf : Measurable f) (hg : Measurable g) {C : ℝ≥0∞}
    (h : μ.map f≤C • volume) :
    (μ.prod ν).map (fun p=>g p.2+f p.1)≤C • volume := by
  have hi := (indepFun_prod (μ := μ) (ν := ν) hf hg).symm
  rw [show (fun p : X×Z=>g p.2+f p.1)=(g ∘ Prod.snd)+(f ∘ Prod.fst) from rfl,
    hi.map_add_eq_map_conv_map (hg.comp measurable_snd) (hf.comp measurable_fst),
    ← Measure.map_map hf measurable_fst,measurePreserving_fst.map_eq,
    ← Measure.map_map hg measurable_snd,measurePreserving_snd.map_eq]
  exact convolutionDomination _ _ h

/-- After an orthogonal rotation, the entire mean can be put in the first
block. The second block contributes a centered quadratic score whose density
cap survives convolution with the unrestricted first block. -/
theorem remove_mean_rows {G A F : Matrix ι ι ℝ} (hG : G.PosDef) (hF : F*Fᵀ=G)
    {k m : ℕ} (M : Matrix ρ ι ℝ) (U : Matrix (Fin k⊕Fin m) ρ ℝ) (hL : Uᵀ*U=1)
    (hR : U*Uᵀ=1) (hM : ∀r j,(U*M) (Sum.inr r) j=0) {C : ℝ≥0∞}
    (h : (rows (Fin m) G).map (rawScore A)≤C • volume) :
    scoreLaw G A M≤C • volume := by
  let top (z : Fin k×ι→ℝ) (r : Fin k) := (U*M) (Sum.inl r)+color F (unflatten z) r
  let g (z : Fin k×ι→ℝ) := rawScore A (top z)
  have hg : Measurable g := by
    apply (measurable_rawScore A).comp
    dsimp [top,color,unflatten,Matrix.mulVec,dotProduct]
    fun_prop
  have hp:=generate_law hG hF hL M
  rw [scoreLaw,← hp.map_eq,Measure.map_map (measurable_rawScore _) hp.measurable]
  have eqn : (rawScore A) ∘ (generate U F M) =
      fun p=>g p.2+rawScore A p.1 := by
    funext p
    have hs := scatter_rotate hL (generate U F M p)
    have ht:=congrArg (fun H : Matrix ι ι ℝ=>(A*H).trace) hs
    rw [rotate_generate hR F M p,trace_scatter,trace_scatter] at ht
    change (∑r,Gram.loss A (generate U F M p r))=_
    rw [← ht,Fintype.sum_sum_type]
    congr 1
    apply Finset.sum_congr rfl;intro r _
    have hz : (rotate U M) (Sum.inr r)=0:=funext (hM r)
    change Gram.loss A (rotate U M (Sum.inr r)+p.1 r)=Gram.loss A (p.1 r)
    rw [hz,zero_add]
  rw [eqn]
  exact product_add_domination (measurable_rawScore _) hg h

/-- One constant for every dimension and all nuisance means. No boundedness of
the mean is required. The cost of the row rotation is at most the number of
columns. -/
theorem uniform_score_domination {G A : Matrix ι ι ℝ} (hG : G.PosDef) (hA : A.IsSymm)
    (hne : A≠0) {c : ℝ} (hc : 0<c) :
    ∃ C>0, ∀ (d : ℕ) (L : ℝ), 0<L →
      c*L≤((d:ℝ)-(Fintype.card ι:ℝ)-2)/2 →
      ∀ M : Matrix (Fin d) ι ℝ, scoreLaw G A M≤ENNReal.ofReal (C/√L) • volume := by
  obtain ⟨B,v,j,hG',he,hj⟩:=quadratic_factor hG hA hne
  refine ⟨1/(2*|v j|)*exp 1/√c,div_pos (mul_pos (div_pos zero_lt_one
    (mul_pos (by norm_num) (abs_pos.mpr hj))) (exp_pos _)) (sqrt_pos.mpr hc),?_⟩
  intro d L hL hd M
  let k:=Fintype.card ι
  let m:=d-k
  have hD : k<d := by dsimp [k];exact_mod_cast (show (Fintype.card ι:ℝ)<(d:ℝ) by nlinarith [mul_pos hc hL])
  have hm : 0<m := Nat.sub_pos_of_lt hD
  have heq : d=k+m := by dsimp [m];omega
  let _ : NeZero m:=⟨by omega⟩
  obtain ⟨U,hR,hL',hM⟩:=support_rotation M k m le_rfl (by simpa using heq)
  apply remove_mean_rows hG hG' M U hL' hR hM
  apply central_score_domination hG' he hj hc hL
  have hm' : (d:ℝ)=(k:ℝ)+(m:ℝ) := by exact_mod_cast heq
  simpa only [Fintype.card_fin] using (show c*L≤((m:ℝ)-2)/2 by dsimp [k] at hm';linarith)

end
end ConfidenceBalls.Contact
