module

public import ConfidenceBalls.TraceSchur

/-! Identification of the residual experiment with the Gaussian law on the
concatenated trusted and diagnostic coordinates, including singular covariance. -/

@[expose] public section

namespace ConfidenceBalls.TraceCovariance

open MeasureTheory ProbabilityTheory Matrix TraceGaussian TraceExperiment WithLp Set
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def pack (z : E ι × E κ) : E (ι ⊕ κ) :=
  toLp 2 (Sum.elim (fun i => z.1 i) (fun j => z.2 j))

def unpack (z : E (ι ⊕ κ)) : E ι × E κ :=
  (toLp 2 (fun i => z (Sum.inl i)),toLp 2 (fun j => z (Sum.inr j)))

@[simp] theorem unpack_pack (z : E ι × E κ) : unpack (pack z)=z := rfl

@[simp] theorem pack_unpack (t : E (ι ⊕ κ)) : pack (unpack t)=t := by
  ext i
  cases i <;> rfl

@[fun_prop] theorem measurable_pack : Measurable (@pack ι κ _ _) := by
  apply (MeasurableEquiv.toLp 2 ((ι ⊕ κ) → ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  cases i <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop

@[fun_prop] theorem measurable_unpack : Measurable (@unpack ι κ _ _) := by
  unfold unpack
  fun_prop

private theorem pack_inner (a b : E ι × E κ) :
    ⟪pack a,pack b⟫ = ⟪a.1,b.1⟫+⟪a.2,b.2⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  exact sumElim_dotProduct_sumElim ..

private theorem pack_char (μ : Measure (E ι)) (ν : Measure (E κ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (b : E ι) (c : E κ) :
    charFun ((μ.prod ν).map pack) (pack (b,c)) = charFun μ b*charFun ν c := by
  rw [charFun_apply,integral_map measurable_pack.aemeasurable (by fun_prop)]
  simp only [charFun_apply]
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [pack_inner,← Complex.exp_add,← add_mul,← Complex.ofReal_add]

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem diag_psd {C : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks C (0:Matrix ι κ ℝ) 0 D).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hC.isHermitian.fromBlocks (by simp) hD.isHermitian)
  intro x
  obtain ⟨u,v,rfl⟩ : ∃ u v, Sum.elim u v=x := ⟨x ∘ Sum.inl,x ∘ Sum.inr,Sum.elim_comp_inl_inr x⟩
  simpa [star_trivial,fromBlocks_mulVec,Function.comp_def] using
    add_nonneg (hC.dotProduct_mulVec_nonneg u) (hD.dotProduct_mulVec_nonneg v)

theorem independent_coordinates {C : Matrix ι ι ℝ} {D : Matrix κ κ ℝ}
    (hC : C.PosSemidef) (hD : D.PosSemidef) (m : E ι) (b : E κ) :
    MeasurePreserving pack ((multivariateGaussian m C).prod (multivariateGaussian b D))
      (multivariateGaussian (pack (m,b)) (fromBlocks C 0 0 D)) := by
  refine ⟨measurable_pack,Measure.ext_of_charFun (funext fun t => ?_)⟩
  obtain ⟨⟨u,v⟩,rfl⟩ : ∃ w, pack w=t := ⟨unpack t,pack_unpack t⟩
  rw [pack_char _ _ u v,charFun_multivariateGaussian hC,
    charFun_multivariateGaussian hD,charFun_multivariateGaussian (diag_psd hC hD),pack_inner,← Complex.exp_add]
  have hq : (pack (u,v)) ⬝ᵥ fromBlocks C 0 0 D *ᵥ (pack (u,v)) =
      u ⬝ᵥ C *ᵥ u+v ⬝ᵥ D *ᵥ v := by
    change Sum.elim (⇑u) (⇑v) ⬝ᵥ _=_
    rw [fromBlocks_mulVec]
    simp [pack,Function.comp_def]
  rw [hq]
  push_cast
  ring_nf

private theorem regression_map (K : Matrix ι κ ℝ) (z : E ι × E κ) :
    mat (fromBlocks (1:Matrix ι ι ℝ) K 0 (1:Matrix κ κ ℝ)) (pack z) =
      pack (z.1+mat K z.2,z.2) := by
  apply WithLp.ofLp_injective
  change _ *ᵥ _=_
  rw [fromBlocks_mulVec]
  simp [pack,mat_apply,Function.comp_def]
  rfl

/-- Concatenation identifies the observation with a single Gaussian having
the stated mean and the full block covariance. -/
theorem original_gaussian {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ) (p : E ι × E κ) :
    MeasurePreserving pack (original C K p)
      (multivariateGaussian (pack p) (fromBlocks (C+K*Kᵀ) K Kᵀ 1)) := by
  let M := fromBlocks (1:Matrix ι ι ℝ) K 0 (1:Matrix κ κ ℝ)
  let m := (p.1-mat K p.2,p.2)
  have hc := (linear_image M (diag_psd hC Matrix.PosSemidef.one) (pack m)).comp
    (independent_coordinates hC Matrix.PosSemidef.one m.1 m.2)
  have hmean : mat M (pack m)=pack p := by simp [M,regression_map,m]
  have hcov : M * fromBlocks C 0 0 (1:Matrix κ κ ℝ) * Mᵀ =
      fromBlocks (C+K*Kᵀ) K Kᵀ 1 := by simp [M,fromBlocks_transpose,fromBlocks_multiply]
  rw [hmean,hcov] at hc
  refine ⟨measurable_pack,?_⟩
  rw [original,Measure.map_map measurable_pack (by fun_prop)]
  convert hc.map_eq using 2
  · funext z
    exact (regression_map K z).symm
  · rfl

/-- The randomized optimization uses precisely the same radius in either
observation space, for every target, honesty family, and width family. -/
theorem radius_eq {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (K : Matrix ι κ ℝ)
    {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V]
    (target : E ι × E κ → V) (A J : Set (E ι × E κ)) (δ : ℝ≥0∞) :
    Experiment.radius (fun p => multivariateGaussian (pack p) (fromBlocks (C+K*Kᵀ) K Kᵀ 1))
      target A J δ = Experiment.radius (original C K) target A J δ := by
  symm
  apply Sufficiency.radius_eq _ _ (Kernel.deterministic pack measurable_pack)
    (Kernel.deterministic unpack measurable_unpack)
  · intro p
    rw [Measure.deterministic_comp_eq_map]
    exact (original_gaussian hC K p).map_eq
  · intro p
    rw [Measure.deterministic_comp_eq_map,← (original_gaussian hC K p).map_eq,
      Measure.map_map measurable_unpack measurable_pack]
    simp [Function.comp_def]

/-- Theorem 7 for the literal joint Gaussian observation with an arbitrary
positive-semidefinite block covariance. -/
theorem paper_trace (I J : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
    (T : (n : ℕ) → Matrix (I n) (I n) ℝ) (K : (n : ℕ) → Matrix (I n) (J n) ℝ)
    (hjoint : ∀ n, (fromBlocks (T n) (K n) (K n)ᵀ (1 : Matrix (J n) (J n) ℝ)).PosSemidef)
    (hn : ∀ n, T n≠0) (L : ℕ → ℝ) (hL : Filter.Tendsto L Filter.atTop Filter.atTop) :
    let S n := K n*(K n)ᵀ
    let r n := (S n).trace/TraceQuantile.scale (T n) (L n)
    let w n := (Experiment.radius
      (fun p => multivariateGaussian (pack p) (fromBlocks (T n) (K n) (K n)ᵀ 1))
      Prod.fst univ {p | p.2=0} (ENNReal.ofReal (Real.exp (-(L n))))).toReal/
      TraceQuantile.normQuantile 0 (T n) (L n)
    (Filter.limsup w Filter.atTop<1 ↔ 0<Filter.liminf r Filter.atTop) ∧
      (Filter.Tendsto r Filter.atTop (nhds 0) → Filter.Tendsto w Filter.atTop (nhds 1)) := by
  have he (n : ℕ) := radius_eq ((TraceCriterion.admissible_block (T n) (K n)).mp (hjoint n))
    (K n) Prod.fst univ {p | p.2=0} (ENNReal.ofReal (Real.exp (-(L n))))
  simp only [sub_add_cancel] at he
  dsimp only
  simp only [he]
  exact TraceCriterion.paper_trace_blocks I J T K hjoint hn L hL

end
end ConfidenceBalls.TraceCovariance
