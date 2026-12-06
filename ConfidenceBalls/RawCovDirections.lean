module

public import ConfidenceBalls.RawCovPair

/-! Simultaneous estimation of finitely many directional variances from
a genuine original-row covariance pilot. Each block contains independent
pairs; their means need never be supplied to the estimator. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

noncomputable section

def pairPilot {Ω : Type*} (m k : ℕ) (T : ℝ) (f : Ω→ℝ) (z : Fin (2*k+1)→Fin m→Ω×Ω) :=
  medianMean m k (fun w => truncateValue T (pairSquare f w)) z

theorem measurable_pairPilot {Ω : Type*} [MeasurableSpace Ω] (m k : ℕ) (T : ℝ) {f : Ω→ℝ}
    (hf : Measurable f) : Measurable (pairPilot m k T f) := by
  apply measurable_medianMean
  unfold truncateValue pairSquare
  fun_prop

def pairMomentConstant (β K : ℝ) := (2:ℝ)^(2+2*β)*(2*(1+K))

theorem pairPilot_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0<m) (k : ℕ) {f : Ω→ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 P)
    {μ β q K T r : ℝ} (hβ : 0<β) (hβ' : β≤1) (hq : 2+2*β≤q) (hT : 0<T) (hr : 0<r)
    (hi : Integrable (fun x => |f x-μ|^q) P) (hM : ∫ x,|f x-μ|^q ∂P≤K)
    (hsize : 16*(T^(1-β)*pairMomentConstant β K)≤(m:ℝ)*r^2) :
    pilotLaw (P.prod P) m k {x | r+T^(-β)*pairMomentConstant β K < |pairPilot m k T f x-variance f P|}≤
      ENNReal.ofReal (exp (-(k:ℝ))) := by
  obtain ⟨hI,hE⟩ := pair_expectation P hf₂
  obtain ⟨hIp,hP⟩ := pair_moment P hf hβ hq hi hM
  have H := truncated_median (P.prod P) hm k (Y := pairSquare f) (by unfold pairSquare;fun_prop)
    (fun z => by unfold pairSquare;positivity) hβ hβ' hT hr hI hIp hP hsize
  rw [hE] at H
  exact H

theorem simultaneous_pairPilot {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ} (hm : 0<m) (k : ℕ)
    (f : J→Ω→ℝ) (μ : J→ℝ) (hf : ∀j,Measurable (f j)) (hf₂ : ∀j,MemLp (f j) 2 P)
    {β q K T r : ℝ} (hβ : 0<β) (hβ' : β≤1) (hq : 2+2*β≤q) (hT : 0<T) (hr : 0<r)
    (hi : ∀j,Integrable (fun x => |f j x-μ j|^q) P) (hM : ∀j,∫ x,|f j x-μ j|^q ∂P≤K)
    (hsize : 16*(T^(1-β)*pairMomentConstant β K)≤(m:ℝ)*r^2) :
    pilotLaw (P.prod P) m k {x | ∃j, r+T^(-β)*pairMomentConstant β K <
      |pairPilot m k T (f j) x-variance (f j) P|}≤(Fintype.card J:ℝ≥0∞)*ENNReal.ofReal (exp (-(k:ℝ))) := by
  let A (j : J) := {x | r+T^(-β)*pairMomentConstant β K < |pairPilot m k T (f j) x-variance (f j) P|}
  have hh (j : J) : pilotLaw (P.prod P) m k (A j)≤ENNReal.ofReal (exp (-(k:ℝ))) :=
    pairPilot_tail P hm k (hf j) (hf₂ j) hβ hβ' hq hT hr (hi j) (hM j) hsize
  have hsub : {x | ∃j, r+T^(-β)*pairMomentConstant β K < |pairPilot m k T (f j) x-variance (f j) P|}⊆⋃j,A j :=
    fun _ hx => Set.mem_iUnion.mpr hx
  apply (measure_mono hsub).trans ((measure_iUnion_fintype_le _ A).trans ?_)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hh j)

end
end ConfidenceBalls.Raw
