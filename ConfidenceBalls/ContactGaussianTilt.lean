module

public import ConfidenceBalls.ContactGaussianGamma
public import ConfidenceBalls.GaussianOrbitReference

/-! Quadratic tilts of the observed Gaussian rows, including a different
deterministic mean in every row. The cumulant and the tilted law are both
identified from the Gaussian density. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

def rawScore (A : Matrix ι ι ℝ) (X : ρ→ι→ℝ) := ∑r,Gram.loss A (X r)

omit [DecidableEq ι] [DecidableEq ρ] in
@[fun_prop] theorem measurable_rawScore (A : Matrix ι ι ℝ) :
    Measurable (rawScore (ρ := ρ) A) := by
  unfold rawScore Gram.loss dotProduct mulVec
  fun_prop

def tiltedCov (G A : Matrix ι ι ℝ) (s : ℝ) := (G⁻¹-(2*s) • A)⁻¹

def tiltedMean (G T : Matrix ι ι ℝ) (m : ι→ℝ) := T *ᵥ (G⁻¹ *ᵥ m)

def rowCumulant (G T : Matrix ι ι ℝ) (m : ι→ℝ) :=
  (log T.det-log G.det + Gram.loss T⁻¹ (tiltedMean G T m)-Gram.loss G⁻¹ m)/2

def cumulant (G T : Matrix ι ι ℝ) (M : Matrix ρ ι ℝ) := ∑r,rowCumulant G T (M r)

def scoreLaw (G A : Matrix ι ι ℝ) (M : Matrix ρ ι ℝ) :=
  (observed G M).map (rawScore A)

omit [DecidableEq ι] in
theorem loss_subtract {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x m : ι→ℝ) :
    Gram.loss A (x-m)=Gram.loss A x-2*(x ⬝ᵥ (A *ᵥ m))+Gram.loss A m := by
  simp only [Gram.loss,mulVec_sub,sub_dotProduct,dotProduct_sub]
  rw [Gram.symm_pair hA m x]
  ring

theorem solve_tiltedMean {T : Matrix ι ι ℝ} (hT : T.PosDef) (G : Matrix ι ι ℝ) (m : ι→ℝ) :
    T⁻¹ *ᵥ tiltedMean G T m=G⁻¹ *ᵥ m := by
  rw [tiltedMean,mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT.det_pos.ne'),one_mulVec]

theorem score_decomposition {G A : Matrix ι ι ℝ} {s : ℝ} (hG : G.PosDef)
    (hP : (G⁻¹-(2*s) • A).PosDef) (m x : ι→ℝ) :
    let T:=tiltedCov G A s
    shiftedScore G T m (tiltedMean G T m) x = s*Gram.loss A x-rowCumulant G T m := by
  let T:=tiltedCov G A s
  have hT : T.PosDef := hP.inv
  have hi : T⁻¹ = G⁻¹-(2*s) • A := by exact Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne')
  dsimp only
  change shiftedScore G T m (tiltedMean G T m) x=_
  rw [shiftedScore,loss_subtract hG.inv.isHermitian.isSymm,loss_subtract hT.inv.isHermitian.isSymm,solve_tiltedMean hT]
  have hx : Gram.loss T⁻¹ x=Gram.loss G⁻¹ x-(2*s)*Gram.loss A x := by
    rw [hi];simp [Gram.loss,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_smul,dotProduct_sub]
  rw [hx,rowCumulant]
  change _=s*Gram.loss A x-(log T.det-log G.det+Gram.loss T⁻¹ (tiltedMean G T m)-Gram.loss G⁻¹ m)/2
  ring

theorem quadratic_change {G A : Matrix ι ι ℝ} {s : ℝ} (hG : G.PosDef)
    (hP : (G⁻¹-(2*s) • A).PosDef) (M : Matrix ρ ι ℝ) :
    let T:=tiltedCov G A s
    (observed G M).withDensity (fun X=>ENNReal.ofReal (exp (s*rawScore A X-cumulant G T M)))=
    observed T (fun r=>tiltedMean G T (M r)) := by
  let T:=tiltedCov G A s
  have hT : T.PosDef := hP.inv
  have he:=sum_change hG hT M (fun r=>tiltedMean G T (M r))
  rw [shiftedRows_eq_observed G M,shiftedRows_eq_observed T (fun r=>tiltedMean G T (M r))] at he
  have hf (X : ρ→ι→ℝ) : ∑r,shiftedScore G T (M r) (tiltedMean G T (M r)) (X r)=
      s*rawScore A X-cumulant G T M := by
    rw [rawScore,cumulant,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _=>score_decomposition hG hP (M r) (X r)
  simpa only [hf] using he

theorem tilted_pushforward {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure Q] {Y : Ω→ℝ} (hY : Measurable Y) {s ψ : ℝ}
    (h : P.withDensity (fun x=>ENNReal.ofReal (exp (s*Y x-ψ)))=Q) :
    (∫y,exp (s*y) ∂P.map Y)=exp ψ ∧ (P.map Y).tilted (fun y=>s*y)=Q.map Y := by
  have h1 := congrArg (fun μ : Measure Ω=>μ univ) h
  simp only [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,measure_univ] at h1
  have hE (x : Ω) : ENNReal.ofReal (exp (s*Y x))=
      ENNReal.ofReal (exp ψ)*ENNReal.ofReal (exp (s*Y x-ψ)) := by
    rw [← ENNReal.ofReal_mul (exp_nonneg _),← exp_add];congr 2;ring
  have hM : (∫y,exp (s*y) ∂P.map Y)=exp ψ := by
    rw [integral_map hY.aemeasurable (by fun_prop),integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _=>(exp_pos _).le) (by fun_prop)]
    simp_rw [hE]
    rw [lintegral_const_mul _ (by fun_prop),h1,mul_one,ENNReal.toReal_ofReal (exp_nonneg _)]
  refine ⟨hM,?_⟩
  ext B hB
  rw [tilted_apply' _ _ hB,hM,setLIntegral_map hB (by fun_prop) hY,
    Measure.map_apply hY hB,← h,withDensity_apply _ (hY hB)]
  simp_rw [exp_sub]

theorem gaussian_tilt {G A : Matrix ι ι ℝ} {s : ℝ} (hG : G.PosDef)
    (hP : (G⁻¹-(2*s) • A).PosDef) (M : Matrix ρ ι ℝ) :
    let T:=tiltedCov G A s
    (∫x,exp (s*x) ∂scoreLaw G A M)=exp (cumulant G T M) ∧
    (scoreLaw G A M).tilted (fun x=>s*x)=scoreLaw T A (fun r=>tiltedMean G T (M r)) :=
  tilted_pushforward (measurable_rawScore A) (quadratic_change hG hP M)

end
end ConfidenceBalls.Contact
