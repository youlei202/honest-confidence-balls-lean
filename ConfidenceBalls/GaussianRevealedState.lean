module

public import ConfidenceBalls.GaussianRevealedDesign

/-! State and orbit maps for disclosing the reliable label. Scaling the
single free bias by its residual standard deviation gives a bijection of
the reliable-face parameter space and preserves the exact nominal shell. -/

@[expose] public section

namespace ConfidenceBalls.Revealed

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection MultiFace GaussianMeanReduction Contact

noncomputable section

variable {σ : Type*} [Fintype σ]

def liftState (t : ℝ) (i : Fin 2) (s : State σ Unit) : State σ (Fin 2) :=
  (s.1,fun r j=>if j=i then t*s.2 r () else 0)

def scalarState (t : ℝ) (i : Fin 2) (s : State σ (Fin 2)) : State σ Unit :=
  (s.1,fun r _=>s.2 r i/t)

theorem lift_reliable (t : ℝ) (i : Fin 2) (s : State σ Unit) : liftState t i s∈nominal (freeFace i) := by
  intro r j hj;exact ite_eq_right (Finset.mem_erase.mp hj).1

theorem lift_surjective {t : ℝ} (ht : t≠0) (i : Fin 2) (s : State σ (Fin 2)) (h : s∈nominal (freeFace i)) :
    liftState t i (scalarState t i s)=s := by
  apply Prod.ext
  · rfl
  funext r j
  by_cases hj : j=i
  · subst j;change (if i=i then t*(s.2 r i/t) else 0)=_;rw [ite_eq_left rfl,mul_div_cancel₀ _ ht]
  · have hz:=h r j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
    change (if j=i then _ else 0)=_;rw [ite_eq_right hj,hz]

theorem singleton_cover (i : Fin 2) : coverage (σ:=σ) {freeFace i}=nominal (freeFace i) := by
  ext s;constructor
  · rintro ⟨A,hA,h⟩;exact Finset.mem_singleton.mp hA ▸ h
  · intro h;exact ⟨_,Finset.mem_singleton_self _,h⟩

theorem lift_mean (G : Full (Fin 2)) (i : Fin 2) (s : State σ Unit) :
    color (basis G i) (mean s.1 s.2)=mean (liftState (freeScale G i) i s).1 (liftState (freeScale G i) i s).2 := by
  funext r j
  change ((insertion i*diagnosticScale (freeScale G i))*ᵥmean s.1 s.2 r) j=_
  rw [← Matrix.mulVec_mulVec]
  cases j with
  | none => simp [insertion,pick,retained,diagnosticScale,Matrix.mulVec,dotProduct,Fintype.sum_option,mean,liftState]
  | some j =>
    by_cases hj : j=i
    · subst j;simp [insertion,pick,retained,diagnosticScale,Matrix.mulVec,dotProduct,Fintype.sum_option,mean,liftState]
    · simp [insertion,pick,retained,diagnosticScale,Matrix.mulVec,dotProduct,Fintype.sum_option,mean,liftState,hj,Ne.symm hj]

theorem lift_gram (L t : ℝ) (i : Fin 2) (s : State σ Unit) :
    scaledGram L (liftState t i s).2=spike (t^2*scaledGram L s.2 () ()) (registry i) := by
  ext j k
  by_cases hj : j=i <;> by_cases hk : k=i
  · subst j;subst k
    simp only [scaledGram,scatter,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,vecMulVec_apply,liftState,ite_true,
      spike,registry,Pi.single_eq_same,mul_one]
    have hh : (∑r,(t*s.2 r ())*(t*s.2 r ()))=t^2*(∑r,s.2 r ()*s.2 r ()):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro r _;ring
    rw [hh];ring
  · subst j;simp [scaledGram,scatter,liftState,spike,registry,hk,vecMulVec_apply]
  · subst k;simp [scaledGram,scatter,liftState,spike,registry,hj,vecMulVec_apply]
  · simp [scaledGram,scatter,liftState,spike,registry,hj,hk,vecMulVec_apply]

theorem lift_orbit {t : ℝ} (ht : t≠0) (i : Fin 2) (s : State σ Unit) (L b : ℝ) :
    (liftState t i s).2∈physicalOrbit σ L (spike b (registry i)) ↔ s.2∈physicalOrbit σ L (oneGram (b/t^2)) := by
  change scaledGram L (liftState t i s).2=_ ↔ scaledGram L s.2=_
  rw [lift_gram]
  constructor
  · intro hh
    have hz:=congrArg (fun H : Matrix (Fin 2) (Fin 2) ℝ=>H i i) hh
    simp only [spike,registry,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,Pi.single_eq_same,mul_one] at hz
    ext j k;cases j;cases k;change scaledGram L s.2 () ()=b/t^2
    exact (eq_div_iff (pow_ne_zero _ ht)).mpr ((mul_comm _ _).trans hz)
  · intro hh
    rw [hh];change spike (t^2*(b/t^2)) (registry i)=_
    rw [mul_div_cancel₀ _ (pow_ne_zero _ ht)]

end
end ConfidenceBalls.Revealed
