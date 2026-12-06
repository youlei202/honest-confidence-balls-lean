module

public import ConfidenceBalls.MultiGaussianFaceModel

/-! A single deterministic honest Gaussian confidence ball covers every
allowed reliability face. On each nominal face it attains the limiting
union-fiber program, up to explicit finite-sample scale and tolerances. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι σ η : Type*} [Fintype ι] [Fintype σ] [Fintype η]
  [DecidableEq ι] [DecidableEq σ] [DecidableEq η]

omit [DecidableEq ι] [DecidableEq σ] in
theorem report_shift (G : Full ι) (τ v p L cut : ℝ)
    (w : (I : Finset ι)→Matrix I I ℝ→(I→ℝ)) (R : (I : Finset ι)→Matrix I I ℝ→ℝ)
    (θ : E σ) (X : Data σ ι) :
    report G τ v p L cut w R (shift θ X)=(θ+(report G τ v p L cut w R X).1,(report G τ v p L cut w R X).2) := by
  have fixed (I : Finset ι) : reportAt G τ v p L I (w I) (R I) (shift θ X)=
      (θ+(reportAt G τ v p L I (w I) (R I) X).1,(reportAt G τ v p L I (w I) (R I) X).2) := by
    simp only [reportAt,diagnostic_shift,estimate_shift]
    rfl
  unfold report
  rw [diagnostic_shift]
  apply fixed

omit [DecidableEq σ] [DecidableEq η] in
theorem good_report {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (A J : Finset ι)
    (hA : A∈F) (hAJ : A⊆J) (b : σ→ι→ℝ) (hJ : ∀ r j,j∈J→b r j=0)
    {v τ p Q L cut cap ε : ℝ} (hv : 0<v) (hτ : 0<τ) (hp : 0<p) (hvt : p*v≤τ) (hQ : p*Q≤1)
    (hL : 0<L) (hsafe : ∀j,safeCut τ (G (some j) (some j)) cut) (hcap : safeCut τ (G none none) cap)
    (w : (I : Finset ι)→Matrix I I ℝ→(I→ℝ)) (R : (I : Finset ι)→Matrix I I ℝ→ℝ)
    (hcover : ∀ I H P,P∈fiber (design G I) (localFaces F I) τ (max cap cut) H→Fiber.loss H P (w I H)≤R I H)
    (hwidth : ∀ I H,(fiber (design G I) (localFaces F I) τ (max cap cut) H).Nonempty →
      R I H≤max 0 (sSup (Fiber.value H '' convexHull ℝ (fiber (design G I) (localFaces F I) τ (max cap cut) H)))+ε)
    (θ : E σ) (X : Data σ ι) (h : orbitAccept η G v Q (scaledGram L X) (scaledGram L (mean 0 b))) :
    let z:=report G τ v p L cut w R (shift θ X)
    edist z.1 θ≤z.2 ∧ z.2≤ENNReal.ofReal (√(L*(frontier G F J τ cut (max cap cut)+ε)/p)) := by
  let Z:=proxy G τ v p (scaledGram L X)
  let I:=retain cut (diag Z)
  let H:=diag (design Z I)
  obtain ⟨hpoint,had⟩:=selected_state hG F A J hA hAJ (mean 0 b) L (fun _=>rfl) hJ hv hτ hp hvt hQ hsafe hcap h
  have hc:= (normalized_loss_le hG X I (w I H) hvt hL).trans (hcover I H _ hpoint)
  have hn : (fiber (design G I) (localFaces F I) τ (max cap cut) H).Nonempty := ⟨_,hpoint⟩
  have hw:= (hwidth I H hn).trans (add_le_add (local_value_le G F I J τ cut _ H had hn) (le_refl ε))
  rw [report_shift]
  constructor
  · rw [edist_dist,dist_eq_norm,add_sub_cancel_left]
    apply ENNReal.ofReal_le_ofReal
    change ‖(WithLp.toLp 2 (estimate X I (w I H)):E σ)‖≤√(L*R I H/p)
    apply le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq]
    change GaussianNorm.normSq (estimate X I (w I H))≤L*R I H/p
    apply (le_div_iff₀ hp).mpr
    have hh := (mul_le_mul_of_nonneg_right hc hL.le)
    rw [mul_assoc,div_mul_cancel₀ _ hL.ne'] at hh
    linarith
  · apply ENNReal.ofReal_le_ofReal
    apply sqrt_le_sqrt
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw hL.le) hp.le

/-- All faces share the deterministic kernel. The sole probability on
the right is the parameter-free Wishart plus chi-square joint pivot. -/
theorem finite_upper {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι))
    (h₀ m : ℕ) (hk : Fintype.card (Option ι)≤h₀) (hd : Fintype.card σ=h₀+m)
    {τ L Q cut cap ε : ℝ} (hτ : 0<τ) (hL : 0<L) (hv : 0<(m:ℝ)/L) (hQ : 0<Q) (hε : 0<ε)
    (hsafe : ∀j,safeCut τ (G (some j) (some j)) cut) (hcap : safeCut τ (G none none) cap) :
    let v:=(m:ℝ)/L
    let p:=shrink τ v Q
    let δ:=(splitLaw (Fin m) (Fin h₀×Option ι) G) (pivotOverflow (Fin m) (Fin h₀×Option ι) G L Q)
    ∃ (k : Experiment.Rule (Data σ ι) (E σ)), IsMarkovKernel k ∧
      Experiment.valid (model G) Prod.fst k (coverage F) ⊤ δ ∧
      ∀ J : Finset ι, (∃ A∈F,A⊆J) → Experiment.valid (model G) Prod.fst k (nominal J)
        (ENNReal.ofReal (√(L*(frontier G F J τ cut (max cap cut)+ε)/p))) δ := by
  let v:=(m:ℝ)/L
  let p:=shrink τ v Q
  obtain ⟨hp,hvt,hpQ⟩:=shrink_spec hτ hv hQ
  choose w R hw hR _ hcover hwidth using fun I : Finset ι=>
    select (design G I) (localFaces F I) hτ hε (max cap cut)
  let f:=report (σ := σ) G τ v p L cut w R
  have hm : Measurable f := measurable_report G τ v p L cut w R hw hR
  let k:=Kernel.deterministic f hm
  let capJ (J : Finset ι):=ENNReal.ofReal (√(L*(frontier G F J τ cut (max cap cut)+ε)/p))
  let δ:=(splitLaw (Fin m) (Fin h₀×Option ι) G) (pivotOverflow (Fin m) (Fin h₀×Option ι) G L Q)
  have valid (J : Finset ι) (hel : ∃ A∈F,A⊆J) : Experiment.valid (model G) Prod.fst k (nominal J) (capJ J) δ := by
    obtain ⟨A,hA,hAJ⟩:=hel
    rintro ⟨θ,b⟩ hJ
    have hs:=shifted_model G θ b
    change (Kernel.deterministic f hm ∘ₘ model G (θ,b)) (Experiment.failure θ (capJ J))≤δ
    rw [Measure.deterministic_comp_eq_map,← hs.map_eq,Measure.map_map hm hs.measurable,
      Measure.map_apply (hm.comp hs.measurable) (Experiment.measurable_failure _ _)]
    let P:=observed G (mean 0 b)
    let bad : Set (Data σ ι):={X|¬orbitAccept (Fin h₀) G v Q (scaledGram L X) (scaledGram L (mean 0 b))}
    have hsub : (f ∘ shift θ) ⁻¹' Experiment.failure θ (capJ J) ⊆ bad := by
      intro X hx ho
      have hh:=good_report hG F A J hA hAJ b hJ hv hτ hp hvt hpQ hL hsafe hcap w R hcover hwidth θ X ho
      exact hx.elim (not_lt.mpr hh.1) (not_lt.mpr hh.2)
    apply (measure_mono hsub).trans
    have he:=full_orbit_pivot hG h₀ m hk hd (mean 0 b) hL Q
    exact (ENNReal.toReal_le_toReal (measure_ne_top P bad) (measure_ne_top _ _)).mp he
  refine ⟨k,inferInstance,?_,valid⟩
  intro s hs
  obtain ⟨A,hA,hs⟩:=hs
  exact Experiment.valid_mono (valid A ⟨A,hA,Subset.rfl⟩) Subset.rfl le_top s hs

end
end ConfidenceBalls.MultiFace
