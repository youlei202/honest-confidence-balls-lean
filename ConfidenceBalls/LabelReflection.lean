module

public import ConfidenceBalls.TraceAveraging

/-! A common diagnostic constrains randomized ball reports under several
different Gaussian regressions. Reflection keeps the displacement of each
candidate conditional mean in the lower bound. -/

@[expose] public section

namespace ConfidenceBalls.LabelReflection

open MeasureTheory ProbabilityTheory Set SingleLower TraceExperiment
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable [MeasurableSpace F] [Fintype ι]

theorem local_bound (gLaw : Measure E) [IsProbabilityMeasure gLaw]
    (hs : MeasurePreserving (fun z : E => -z) gLaw gLaw)
    (reports : Measure (Report E)) [IsProbabilityMeasure reports] (m : E) (a : ℝ)
    {r : ℝ} (hr : 0≤r) :
    reports {p | p.2≤ENNReal.ofReal r ∧ r^2<‖p.1+m‖^2+a} ≤
      gLaw {g | ‖g‖^2<a} + 2*(∫⁻ g, reports (Experiment.failure (-(m+g)) ⊤) ∂gLaw) := by
  let μ := gLaw.prod reports
  let lo := {g : E | ‖g‖^2<a}
  let bad := {p : Report E | p.2≤ENNReal.ofReal r ∧ r^2<‖p.1+m‖^2+a}
  let miss := {z : E × Report E | z.2.2 < edist z.2.1 (-(m+z.1))}
  have hm : MeasurableSet miss := measurableSet_lt (by fun_prop) (by fun_prop)
  have he : μ miss = ∫⁻ g, reports (Experiment.failure (-(m+g)) ⊤) ∂gLaw := by
    rw [show μ=gLaw.prod reports from rfl,Measure.prod_apply hm]
    apply lintegral_congr
    intro g
    congr 1
    ext z
    simp [miss,Experiment.failure]
  have hpair : ∀ z ∈ loᶜ ×ˢ bad, z ∈ miss ∨ (-z.1,z.2) ∈ miss := by
    rintro ⟨g,p⟩ ⟨hg,hp⟩
    have hg' : a≤‖g‖^2 := le_of_not_gt hg
    have hsq : r^2<‖p.1+m‖^2+‖g‖^2 := hp.2.trans_le (add_le_add_right hg' _)
    have hdis (x : E) : edist p.1 (-(m+x))=ENNReal.ofReal ‖(p.1+m)+x‖ := by
      rw [edist_dist,dist_eq_norm]; congr 2; abel
    have hh : r<‖(p.1+m)+g‖ ∨ r<‖(p.1+m)-g‖ := by
      by_contra! h
      have h₁ := (sq_le_sq₀ (norm_nonneg _) hr).mpr h.1
      have h₂ := (sq_le_sq₀ (norm_nonneg _) hr).mpr h.2
      linarith [norm_add_sq_real (p.1+m) g,norm_sub_sq_real (p.1+m) g]
    rcases hh with h|h
    · exact Or.inl (hp.1.trans_lt (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mpr h).trans_eq (hdis g).symm))
    · rw [sub_eq_add_neg] at h
      exact Or.inr (hp.1.trans_lt (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mpr h).trans_eq (hdis (-g)).symm))
  have hrisk := LowerBounds.reflection_mass μ (hs.prod (MeasurePreserving.id reports)) hm hpair
  have sub : (univ : Set E) ×ˢ bad ⊆ lo ×ˢ univ ∪ loᶜ ×ˢ bad := by
    intro z hz
    by_cases h : z.1∈lo
    · exact Or.inl ⟨h,trivial⟩
    · exact Or.inr ⟨h,hz.2⟩
  have h := (measure_mono (μ := μ) sub).trans ((measure_union_le _ _).trans (add_le_add_right hrisk _))
  simpa only [μ,Measure.prod_prod,measure_univ,one_mul,mul_one,he] using h

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The gap between competing conditional means is the weighted variance
of those means. A single reported center incurs at least that variance plus
the weighted residual energy for some alternative. -/
theorem mixture_witness (p : ι → ℝ) (hp : ∀ j, 0≤p j) (h1 : ∑ j,p j=1)
    (m : ι → E) (a : ι → ℝ) (u : E) {s : ℝ}
    (h : s < (∑ j, p j*(‖m j‖^2+a j))-‖∑ j,p j • m j‖^2) :
    ∃ j, s<‖u+m j‖^2+a j := by
  by_contra! hc
  have hub := Finset.sum_le_sum (s := Finset.univ) fun j _ => mul_le_mul_of_nonneg_left (hc j) (hp j)
  rw [← Finset.sum_mul,h1,one_mul] at hub
  let M := ∑ j, p j • m j
  have hv : (∑ j, p j*(‖u+m j‖^2+a j)) =
      (∑ j, p j*(‖m j‖^2+a j))+‖u+M‖^2-‖M‖^2 := by
    have hi : (∑ j, p j*⟪u,m j⟫)=⟪u,M⟫ := by simp [M,inner_sum,real_inner_smul_right]
    simp_rw [norm_add_sq_real]
    have hx (j : ι) : p j * (‖u‖^2+2*⟪u,m j⟫+‖m j‖^2+a j) =
        p j*(‖m j‖^2+a j)+p j*‖u‖^2+2*(p j*⟪u,m j⟫) := by ring
    simp_rw [hx,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,h1,one_mul,hi]
    ring
  rw [hv] at hub
  linarith [sq_nonneg ‖u+M‖]

/-- At every observation, a width error or a coverage error under one of
the competing conditional laws accounts for a report that cannot fit all
the alternatives. The same randomized reporting law is used throughout. -/
theorem common_diagnostic (q : Measure F) [IsProbabilityMeasure q] (Q : ι → Measure E)
    [∀ j, IsProbabilityMeasure (Q j)] (hs : ∀ j, MeasurePreserving (fun z : E => -z) (Q j) (Q j))
    (m : ι → F → E) (hm : ∀ j, Measurable (m j)) (a p : ι → ℝ) (hp : ∀ j, 0≤p j)
    (h1 : ∑ j,p j=1) (k : Experiment.Rule F E) [IsMarkovKernel k] {r : ℝ} (hr : 0≤r) :
    q {d | r^2 < (∑ j, p j*(‖m j d‖^2+a j))-‖∑ j, p j • m j d‖^2} ≤
      (∫⁻ d, wideAt k (ENNReal.ofReal r) d ∂q) +
      ∑ j, ((Q j) {g | ‖g‖^2<a j}+2*∫⁻ d, ∫⁻ g, k d (Experiment.failure (-(m j d+g)) ⊤) ∂Q j ∂q) := by
  let good := {d | r^2 < (∑ j, p j*(‖m j d‖^2+a j))-‖∑ j, p j • m j d‖^2}
  let w := wideAt k (ENNReal.ofReal r)
  let lo (j : ι) := (Q j) {g | ‖g‖^2<a j}
  let miss (j : ι) (d : F) := ∫⁻ g, k d (Experiment.failure (-(m j d+g)) ⊤) ∂Q j
  have hm' (j : ι) : Measurable (miss j) := by
    apply Measurable.lintegral_prod_right' (ν := Q j) (f := fun z : F × E => k z.1 (Experiment.failure (-(m j z.1+z.2)) ⊤))
    let c : Kernel (F × E) (Report E) := k.comap Prod.fst measurable_fst
    exact Kernel.measurable_kernel_prodMk_left (κ := c)
      (show MeasurableSet {z : (F × E) × Report E | z.2∈Experiment.failure (-(m j z.1.1+z.1.2)) ⊤} by
        change MeasurableSet ({z : (F × E) × Report E | z.2.2<edist z.2.1 (-(m j z.1.1+z.1.2))} ∪ {z | (⊤:ℝ≥0∞)<z.2.2})
        exact (measurableSet_lt (by fun_prop) (by fun_prop)).union (measurableSet_lt measurable_const (by fun_prop)))
  have hloc (d : F) (hd : d∈good) : 1≤w d+∑ j,(lo j+2*miss j d) := by
    let bad j := {z : Report E | z.2≤ENNReal.ofReal r ∧ r^2<‖z.1+m j d‖^2+a j}
    have hu : (univ : Set (Report E)) ⊆ {z | ENNReal.ofReal r<z.2} ∪ ⋃ j, bad j := by
      intro z _
      by_cases hw : ENNReal.ofReal r<z.2
      · exact Or.inl hw
      obtain ⟨j,hj⟩ := mixture_witness p hp h1 (fun j => m j d) a z.1 hd
      exact Or.inr (mem_iUnion.mpr ⟨j,le_of_not_gt hw,hj⟩)
    have hh := (measure_mono (μ := k d) hu).trans ((measure_union_le _ _).trans (add_le_add_right (measure_iUnion_le _) _))
    rw [measure_univ,tsum_fintype] at hh
    exact hh.trans (add_le_add_right (Finset.sum_le_sum (fun j _ => local_bound (Q j) (hs j) (k d) (m j d) (a j) hr)) _)
  have hG : MeasurableSet good := measurableSet_lt measurable_const (by fun_prop)
  calc
    q good = ∫⁻ d in good, 1 ∂q := by simp
    _ ≤ ∫⁻ d, w d+∑ j,(lo j+2*miss j d) ∂q :=
      (setLIntegral_mono' hG hloc).trans (setLIntegral_le_lintegral _ _)
    _ = _ := by
      rw [lintegral_add_left (measurable_wideAt k _),lintegral_finsetSum (f := fun j d => lo j+2*miss j d) _ (fun j _ =>
        measurable_const.add (measurable_const.mul (hm' j)))]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_const_mul 2 (hm' j)]

end
end ConfidenceBalls.LabelReflection
