module

public import ConfidenceBalls.MultiWishartGeometry

/-! A true confidence calibration on the entire Gram cone, including the
singular boundary and unbounded matrices. Finite likelihood-ratio tests
give the same limiting unit budget as the local probability exponent. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

theorem tilt_tail [Nonempty ρ] {G T : Matrix ι ι ℝ} (hG : G.PosDef) (hT : T.PosDef) (q : ℝ) :
    (rows ρ G).real {X | q<score G T (empirical X)} ≤ exp (-(Fintype.card ρ:ℝ)*q) := by
  let d : ℝ := Fintype.card ρ
  let A := {X : ρ→ι→ℝ | q<score G T (empirical X)}
  have hm : MeasurableSet A := measurableSet_lt measurable_const ((continuous_score _ _).measurable.comp measurable_empirical)
  have he (H : Matrix ι ι ℝ) : score T G H= -score G T H := by
    unfold score; simp only [Matrix.sub_mul,Matrix.trace_sub];ring
  have hd : 0≤d := Nat.cast_nonneg _
  have hb : rows ρ G A ≤ ENNReal.ofReal (exp (-d*q))*rows ρ T A := by
    rw [← wishart_tilt (ρ := ρ) hT hG,withDensity_apply _ hm,← setLIntegral_const]
    apply setLIntegral_mono' hm
    intro X hX
    apply ENNReal.ofReal_le_ofReal;apply exp_le_exp.mpr
    rw [he]; change d*(-score G T (empirical X))≤ -d*q
    have ht : q<score G T (empirical X) := hX
    linarith [mul_le_mul_of_nonneg_left ht.le hd]
  have hs := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (rows ρ T) A)) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_nonneg _)] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left (measureReal_le_one (μ := rows ρ T)) (exp_nonneg _)).trans_eq (mul_one _))

def Test (ι : Type*) [Fintype ι] := {T : Matrix ι ι ℝ // T.PosDef}

theorem finite_cover {G : Matrix ι ι ℝ} (hG : G.PosDef) {a b : ℝ} (hab : a<b) :
    ∃ J : Finset (Test ι), ∀ {ρ : Type*} [Fintype ρ] (X : ρ→ι→ℝ), empirical X∈bad G b →
      ∃ T∈J, a<score G T.val (empirical X) := by
  classical
  obtain ⟨T0,hT0,R,hR⟩:=trace_witness hG a
  let cube : Set (Matrix ι ι ℝ) := Set.pi univ (fun _=>Set.pi univ (fun _=>Icc (-R) R))
  have hc : IsCompact cube := isCompact_univ_pi (fun _=>isCompact_univ_pi (fun _=>isCompact_Icc))
  let U (T : Test ι) := {H : Matrix ι ι ℝ | a<score G T.val H}
  have ho T : IsOpen (U T) := isOpen_lt continuous_const (continuous_score _ _)
  have hcov : cube ∩ bad G b ⊆ ⋃T:Test ι, U T := by
    intro H hH
    obtain ⟨T,hT,ht⟩:=witness hH.2 hab
    exact mem_iUnion.mpr ⟨⟨T,hT⟩,ht⟩
  obtain ⟨s,hs⟩:=(hc.inter_right (closed_bad G b)).elim_finite_subcover U ho hcov
  refine ⟨insert ⟨T0,hT0⟩ s,?_⟩
  intro ρ _ X hX
  by_cases ht : R<(empirical X).trace
  · exact ⟨⟨T0,hT0⟩,Finset.mem_insert_self ..,hR _ ht⟩
  · have hcube : empirical X∈cube := by
      intro i _ j _
      exact abs_le.mp ((entry_le_trace X i j).trans (not_lt.mp ht))
    obtain ⟨T,hT⟩:=mem_iUnion.mp (hs ⟨hcube,hX⟩)
    obtain ⟨ht,hv⟩:=mem_iUnion.mp hT
    exact ⟨T,Finset.mem_insert_of_mem ht,hv⟩

/-- Uniform in row number, the full probability of the rate superlevel
set is bounded by a fixed finite multiple of the requested exponential. -/
theorem global_upper {G : Matrix ι ι ℝ} (hG : G.PosDef) {a b : ℝ} (hab : a<b) :
    ∃ C : ℝ, 0<C ∧ ∀ {ρ : Type*} [Fintype ρ] [Nonempty ρ],
      (rows ρ G).real (empirical ⁻¹' bad G b) ≤ C*exp (-(Fintype.card ρ:ℝ)*a) := by
  obtain ⟨J,hJ⟩:=finite_cover hG hab
  refine ⟨(J.card:ℝ)+1,by positivity,?_⟩
  intro ρ _ _
  let f (T : Test ι) := {X : ρ→ι→ℝ | a<score G T.val (empirical X)}
  have hsub : empirical ⁻¹' bad G b ⊆ ⋃T∈J, f T := by
    intro X hX
    obtain ⟨T,ht,hv⟩ := hJ X hX
    exact mem_iUnion.mpr ⟨T,mem_iUnion.mpr ⟨ht,hv⟩⟩
  apply (measureReal_mono (μ := rows ρ G) hsub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le J f).trans
  calc
    _ ≤ ∑ _T∈J, exp (-(Fintype.card ρ:ℝ)*a) := Finset.sum_le_sum (fun T _=>tilt_tail hG T.property a)
    _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul];linarith [exp_pos (-(Fintype.card ρ:ℝ)*a)]

theorem global_calibration {G : Matrix ι ι ℝ} (hG : G.PosDef) {q η : ℝ} (hη : 0<η) :
    ∃ d₀ : ℕ, ∀ {ρ : Type*} [Fintype ρ] [Nonempty ρ], d₀≤Fintype.card ρ →
      (rows ρ G).real (empirical ⁻¹' bad G (q+η)) ≤ exp (-(Fintype.card ρ:ℝ)*q) := by
  obtain ⟨C,hC,h⟩:=global_upper hG (a := q+η/2) (b := q+η) (by linarith)
  obtain ⟨d₀,hd₀⟩:=exists_nat_ge (2*log C/η)
  refine ⟨d₀,?_⟩
  intro ρ _ _ hd
  have hc : 2*log C≤(Fintype.card ρ:ℝ)*η := (div_le_iff₀ hη).mp
    (hd₀.trans (by exact_mod_cast hd))
  apply (h (ρ := ρ)).trans
  conv_lhs => lhs;rw [← exp_log hC]
  rw [← exp_add];apply exp_le_exp.mpr;linarith

end
end ConfidenceBalls.MultiGaussian
