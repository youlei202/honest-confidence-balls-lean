module

public import ConfidenceBalls.MultiWishart

/-! Additive calibration of the central Gram and the independent squared
noise on finitely many mean-support rows. The two energies spend one
combined confidence budget. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Matrix Topology

noncomputable section

variable {ι ρ γ : Type*} [Fintype ι] [Fintype ρ] [Fintype γ] [DecidableEq ι]

def noiseEnergy (z : γ→ℝ) := GaussianNorm.normSq z/2

@[fun_prop] theorem measurable_noiseEnergy : Measurable (noiseEnergy : (γ→ℝ)→ℝ) := by
  unfold noiseEnergy GaussianNorm.normSq; fun_prop

theorem noiseEnergy_nonneg (z : γ→ℝ) : 0≤noiseEnergy z := div_nonneg (GaussianNorm.normSq_nonneg _) (by norm_num)

def noiseLaw (γ : Type*) [Fintype γ] := GaussianNorm.law (0 : γ→ℝ)

instance : IsProbabilityMeasure (noiseLaw γ) := inferInstanceAs (IsProbabilityMeasure (GaussianNorm.law _))

theorem energy_moment {s : ℝ} (hs : s<1) :
    ∫⁻ z, ENNReal.ofReal (exp (s*noiseEnergy z)) ∂noiseLaw γ =
      ENNReal.ofReal (exp ((Fintype.card γ : ℝ)*log (1-s)⁻¹/2)) := by
  let v : ℝ≥0 := ⟨(1-s)⁻¹,(inv_pos.mpr (sub_pos.mpr hs)).le⟩
  have hv : 0<v := by exact_mod_cast inv_pos.mpr (sub_pos.mpr hs)
  have he : Radial.optimalTilt v = s/2 := by change (1-((1-s)⁻¹)⁻¹)/2=_;rw [inv_inv];ring
  have hm := GaussianNorm.quadratic_moment (0:γ→ℝ) hv
  rw [he] at hm
  have h0 : GaussianNorm.normSq (0:γ→ℝ)=0 := by simp [GaussianNorm.normSq]
  simp only [h0,mul_zero,zero_div,add_zero] at hm
  have hfun (z:γ→ℝ) : s*noiseEnergy z = (s/2)*GaussianNorm.normSq z := by dsimp [noiseEnergy];ring
  simp_rw [hfun]
  have hi : Integrable (fun z=>exp (s/2*GaussianNorm.normSq z)) (noiseLaw γ) := by
    by_contra hn
    rw [show GaussianNorm.law (0:γ→ℝ)=noiseLaw γ from rfl,integral_undef hn] at hm
    exact (exp_pos _).ne' hm.symm
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun z=>exp_nonneg _))]
  exact congrArg ENNReal.ofReal hm

def splitLaw (ρ γ : Type*) [Fintype ρ] [Fintype γ] (G : Matrix ι ι ℝ) :=
  (rows ρ G).prod (noiseLaw γ)

instance (G : Matrix ι ι ℝ) : IsProbabilityMeasure (splitLaw ρ γ G) :=
  inferInstanceAs (IsProbabilityMeasure ((rows ρ G).prod (noiseLaw γ)))

theorem combined_tilt [Nonempty ρ] {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) {s : ℝ}
    (hs : s<1) (a : ℝ) :
    let d : ℝ := Fintype.card ρ
    (splitLaw ρ γ G).real {p | d*a<d*score G T (empirical p.1)+s*noiseEnergy p.2} ≤
      exp ((Fintype.card γ : ℝ)*log (1-s)⁻¹/2-d*a) := by
  let d : ℝ := Fintype.card ρ
  let f (z : ρ→ι→ℝ) := ENNReal.ofReal (exp (d*score G T (empirical z)))
  let g (z : γ→ℝ) := ENNReal.ofReal (exp (s*noiseEnergy z))
  have mf : Measurable f := by dsimp [f];exact ((measurable_const.mul ((continuous_score _ _).measurable.comp measurable_empirical)).exp).ennreal_ofReal
  have mg : Measurable g := by dsimp [g];fun_prop
  have hf : ∫⁻ z,f z ∂rows ρ G=1 := by
    have ht := congrArg (fun μ : Measure (ρ→ι→ℝ)=>μ univ) (wishart_tilt (ρ := ρ) hG hT)
    simpa only [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,measure_univ] using ht
  let k := (Fintype.card γ : ℝ)*log (1-s)⁻¹/2
  have mm : Measurable (fun p : (ρ→ι→ℝ) × (γ→ℝ)=>f p.1*g p.2) := (mf.comp measurable_fst).mul (mg.comp measurable_snd)
  have hm : ∫⁻ z,f z.1*g z.2 ∂splitLaw ρ γ G=ENNReal.ofReal (exp k) := by
    rw [splitLaw,lintegral_prod _ mm.aemeasurable]
    simp_rw [lintegral_const_mul _ mg,show ∫⁻ z,g z ∂noiseLaw γ=ENNReal.ofReal (exp k) from energy_moment hs]
    rw [lintegral_mul_const _ mf,hf,one_mul]
  let A := {p : (ρ→ι→ℝ) × (γ→ℝ) | d*a<d*score G T (empirical p.1)+s*noiseEnergy p.2}
  let l := ENNReal.ofReal (exp (d*a))
  have hmk := mul_meas_ge_le_lintegral (μ := splitLaw ρ γ G) mm l
  have hsub : A ⊆ {p | l≤f p.1*g p.2} := by
    intro p hp
    dsimp [f,g,l];rw [← ENNReal.ofReal_mul (exp_nonneg _),← exp_add]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (le_of_lt hp))
  have hst := (mul_le_mul_right (measure_mono (μ := splitLaw ρ γ G) hsub) l).trans hmk
  rw [hm] at hst
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hst
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_nonneg _),ENNReal.toReal_ofReal (exp_nonneg _)] at hreal
  change exp (d*a)*(splitLaw ρ γ G).real A≤exp k at hreal
  change (splitLaw ρ γ G).real A≤exp (k-d*a)
  rw [exp_sub]
  exact (le_div_iff₀ (exp_pos _)).mpr (by linarith)

theorem combined_cover {G : Matrix ι ι ℝ} (hG : G.PosDef) {a b : ℝ} (hab : a<b) :
    ∃ (s : ℝ), 0<s ∧ s<1 ∧ ∃ J : Finset (Test ι), ∀ {ρ : Type*} [Fintype ρ]
      (X : ρ→ι→ℝ) (u : ℝ), 0≤u → empirical X∈bad G (b-u) →
      ∃ T∈J, a<score G T.val (empirical X)+s*u := by
  classical
  let W := 2*(|a|+1)
  have hW : 0<W := by dsimp [W];positivity
  let e := min (1/2) ((b-a)/(2*W))
  let s := 1-e
  have he : 0<e := lt_min (by norm_num) (div_pos (sub_pos.mpr hab) (by positivity))
  have hf : e≤1/2 := min_le_left ..
  have heW : e*W ≤ (b-a)/2 := by
    linarith [(le_div_iff₀ (by positivity : 0<2*W)).mp (min_le_right (1/2 : ℝ) ((b-a)/(2*W)))]
  have hs : 0<s := by dsimp [s];linarith
  have hs' : s<1 := by dsimp [s];linarith
  obtain ⟨T0,hT0,R,hR⟩:=trace_witness hG a
  let cube : Set (Matrix ι ι ℝ) := Set.pi univ (fun _=>Set.pi univ (fun _=>Icc (-R) R))
  have hc : IsCompact cube := isCompact_univ_pi (fun _=>isCompact_univ_pi (fun _=>isCompact_Icc))
  let S := {p : Matrix ι ι ℝ × ℝ | p.1∈bad G (b-p.2)}
  have hclosed : IsClosed S := by
    change IsClosed ({p : Matrix ι ι ℝ × ℝ | p.1.PosSemidef} ∩
      {p : Matrix ι ι ℝ × ℝ | p.1.det≤exp ((G⁻¹*p.1).trace-(Fintype.card ι : ℝ)+log G.det-2*(b-p.2))})
    exact (isClosed_setOfPred_posSemidef.preimage continuous_fst).inter (isClosed_le (by fun_prop) (by fun_prop))
  let U (T : Test ι) := {p : Matrix ι ι ℝ × ℝ | a<score G T.val p.1+s*p.2}
  have ho T : IsOpen (U T) := isOpen_lt continuous_const (((continuous_score _ _).comp continuous_fst).add
    (continuous_const.mul continuous_snd))
  have hcover : (cube ×ˢ Icc 0 W)∩S ⊆ ⋃T:Test ι, U T := by
    intro p hp
    have hu : p.2≤W := hp.1.2.2
    have hw : a-s*p.2 < b-p.2 := by
      dsimp [s];nlinarith [mul_le_mul_of_nonneg_left hu he.le]
    obtain ⟨T,hT,ht⟩:=witness hp.2 hw
    exact mem_iUnion.mpr ⟨⟨T,hT⟩,by change a<score G T p.1+s*p.2;linarith⟩
  obtain ⟨J,hJ⟩:=((hc.prod isCompact_Icc).inter_right hclosed).elim_finite_subcover U ho hcover
  refine ⟨s,hs,hs',insert ⟨G,hG⟩ (insert ⟨T0,hT0⟩ J),?_⟩
  intro ρ _ X u hu hbad
  by_cases huW : W<u
  · refine ⟨⟨G,hG⟩,Finset.mem_insert_self ..,?_⟩
    have hb : a<W/2 := by dsimp [W];linarith [le_abs_self a]
    simp only [score,sub_self,Matrix.zero_mul,Matrix.trace_zero,zero_div,zero_add]
    dsimp only [s]; nlinarith [mul_le_mul_of_nonneg_right hf hu]
  by_cases htr : R<(empirical X).trace
  · exact ⟨⟨T0,hT0⟩,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
      (hR _ htr).trans_le (le_add_of_nonneg_right (mul_nonneg hs.le hu))⟩
  · have hcube : empirical X∈cube := by
      intro i _ j _;exact abs_le.mp ((entry_le_trace X i j).trans (not_lt.mp htr))
    obtain ⟨T,ht⟩:=mem_iUnion.mp (hJ (a := (empirical X,u)) ⟨⟨hcube,hu,not_lt.mp huW⟩,hbad⟩)
    obtain ⟨ht',hv⟩:=mem_iUnion.mp ht
    exact ⟨T,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht'),hv⟩

end
end ConfidenceBalls.MultiGaussian
