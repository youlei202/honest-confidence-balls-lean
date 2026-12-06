module

public import ConfidenceBalls.ContactWindowLowerSeparation
public import ConfidenceBalls.ContactWindowLowerTests

/-! Reflection in two moving conditional Gaussian regressions on their
common observation box. The probability of that box can tend to zero. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian MultiFace TraceGaussian TraceExperiment LabelReflection
open scoped ENNReal Topology

noncomputable section

theorem conditional_contradiction {ι : Type*} [Fintype ι] (d : ℕ→ℕ) [∀n,NeZero (d n)] (L : ℕ→ℝ)
    (hd : Tendsto (fun n=>(d n:ℝ)) atTop atTop) {c : ℝ} (T : ℕ→DiagnosticMatrix) (P : (n:ℕ)→Set (Fin (d n)→Fin 2→ℝ))
    (k : (n:ℕ)→Experiment.Rule (Matrix (Fin (d n)) (Fin 2) ℝ) (E (Fin (d n)))) [∀n,IsMarkovKernel (k n)]
    (V : ℕ→ι→Matrix Unit Unit ℝ) (w : ℕ→ι→Fin 2→ℝ) (p a : ι→ℝ) (hp : ∀j,0≤p j) (hs : ∑j,p j=1)
    {V₀ : ι→Matrix Unit Unit ℝ} (hv : ∀j,Tendsto (fun n=>V n j) atTop (𝓝 (V₀ j))) (hV₀ : ∀j,(V₀ j).PosSemidef)
    (hV : ∀ᶠ n in atTop,∀j,(V n j).PosSemidef) (ha : ∀j,a j<V₀ j () ())
    (hM : ∀ᶠ n in atTop, (rows (Fin (d n)) (T n)) (P n)≠0)
    (hW : Tendsto (fun n=> ((rows (Fin (d n)) (T n)) (P n))⁻¹*(∫⁻X in P n,wideAt (k n) (ENNReal.ofReal (√(L n*c))) X ∂rows (Fin (d n)) (T n))) atTop (𝓝 0))
    (hm : ∀j,Tendsto (fun n=>((rows (Fin (d n)) (T n)) (P n))⁻¹*
      (∫⁻X in P n,conditionalMiss (k n) (V n j) (w n j) X ∂rows (Fin (d n)) (T n))) atTop (𝓝 0))
    (hgap : ∀ᶠ n in atTop,∀X∈P n,(√(L n*c))^2<separation (Studies.diagGram X) p (fun j=>(d n:ℝ)*a j) (w n)) : False := by
  let I n:=((rows (Fin (d n)) (T n)) (P n))⁻¹
  let W n:=I n*(∫⁻X in P n,wideAt (k n) (ENNReal.ofReal (√(L n*c))) X ∂rows (Fin (d n)) (T n))
  let m j n:=I n*(∫⁻X in P n,conditionalMiss (k n) (V n j) (w n j) X ∂rows (Fin (d n)) (T n))
  let lo j n:=(residualLaw (Fin (d n)) (V n j)) {g | ‖g‖^2<(d n:ℝ)*a j}
  have hb (j : ι) : Tendsto (fun n=>lo j n+2*m j n) atTop (𝓝 0):=by
    simpa only [zero_add,mul_zero] using (moving_residual_tail d hd (hV₀ j) (hv j) (hV.mono fun _ h=>h j) (ha j)).add
      (ENNReal.Tendsto.const_mul (hm j) (a:=2) (Or.inr (by norm_num)))
  have ht : Tendsto (fun n=>W n+∑j,(lo j n+2*m j n)) atTop (𝓝 0):=by
    simpa only [Finset.sum_const_zero,add_zero] using hW.add (tendsto_finsetSum Finset.univ (fun j _=>hb j))
  have he : ∀ᶠ n in atTop,(1:ℝ≥0∞)≤W n+∑j,(lo j n+2*m j n):=by
    filter_upwards [hgap,hM,hV] with n hn hm' hv'
    let Q : Measure (Matrix (Fin (d n)) (Fin 2) ℝ) := rows (Fin (d n)) (T n)
    let _ : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (rows (Fin (d n)) (T n)))
    exact box_reflection Q hm' p (fun j=>(d n:ℝ)*a j) hp hs (V n) hv' (w n) (k n) (sqrt_nonneg _) hn
  exact one_ne_zero (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht he) bot_le)

end
end ConfidenceBalls.Contact
