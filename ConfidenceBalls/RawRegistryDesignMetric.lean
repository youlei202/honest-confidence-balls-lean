module

public import ConfidenceBalls.RawRegistryPerturbation
public import ConfidenceBalls.RawRegistryDesign

/-! A convergent sequence of fitted study blocks lies between two scalar
multiples of its limit. The factor enclosure also bounds every possible
true covariance at the same pilot tolerance. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def indexed (G : Full (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ:=G.submatrix studyId.symm studyId.symm

def floorBound (G : Full (Fin 2)) (lo : ℝ) : Prop:=∀u : Fin 3→ℝ,lo*(∑i,u i^2)≤quadratic (indexed G) u

theorem indexed_block {d : ℕ} (p : StudyDesign d) : indexed (block p)=p.covariance := by
  ext i j;simp [indexed,block,Matrix.submatrix_apply]

theorem study_floor {d : ℕ} (p : StudyDesign d) {lo top : ℝ} (h : BoundedStudy p lo top) : floorBound (block p) lo := by
  intro u;rw [indexed_block];exact (h u).1

theorem loss_indexed (G : Full (Fin 2)) (x : Option (Fin 2)→ℝ) :
    Gram.loss G x=quadratic (indexed G) (fun j=>x (studyId.symm j)) := by
  unfold Gram.loss dotProduct quadratic
  rw [← studyId.sum_comp (fun i=>∑j,x (studyId.symm i)*indexed G i j*x (studyId.symm j))]
  apply Finset.sum_congr rfl
  intro i _
  change x i*(∑j,G i j*x j)=_
  rw [Finset.mul_sum,← studyId.sum_comp (fun j=>x (studyId.symm (studyId i))*indexed G (studyId i) j*x (studyId.symm j))]
  simp only [indexed,Matrix.submatrix_apply,Equiv.symm_apply_apply,mul_assoc]

def gap (S G : Full (Fin 2)):=∑i,∑j,|S i j-G i j|

theorem gap_nonneg (S G : Full (Fin 2)) : 0≤gap S G:=by unfold gap;positivity

theorem close_sandwich {G S : Full (Fin 2)} (hG : G.IsHermitian) (hS : S.IsHermitian) {lo : ℝ} (hlo : 0<lo) (hbase : floorBound G lo) :
    let e:=3*gap S G/lo
    (S-(1-e)•G).PosSemidef ∧ ((1+e)•G-S).PosSemidef := by
  let e:=3*gap S G/lo
  have hen (i j : Fin 3) : |indexed S i j-indexed G i j|≤gap S G:=
    (Finset.single_le_sum (fun k _=>abs_nonneg (S (studyId.symm i) k-G (studyId.symm i) k)) (Finset.mem_univ (studyId.symm j))).trans
      (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun z _=>abs_nonneg (S k z-G k z))) (Finset.mem_univ (studyId.symm i)))
  have hh (x : Option (Fin 2)→ℝ) : (1-e)*Gram.loss G x≤Gram.loss S x ∧ Gram.loss S x≤(1+e)*Gram.loss G x:=by
    simp only [loss_indexed]
    exact relative_quadratic (indexed S) (indexed G) hlo (gap_nonneg S G) hen hbase _
  constructor
  · apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr;refine ⟨hS.sub (hG.smul (by rfl)),?_⟩
    intro x
    simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,sub_nonneg,Gram.loss] using (hh x).1
  · apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr;refine ⟨(hG.smul (by rfl)).sub hS,?_⟩
    intro x
    simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,sub_nonneg,Gram.loss] using (hh x).2

theorem gap_limit {S : ℕ→Full (Fin 2)} {G : Full (Fin 2)} (h : Tendsto S atTop (𝓝 G)) :
    Tendsto (fun n=>gap (S n) G) atTop (𝓝 0) := by
  have hc : Continuous (fun X=>gap X G):=by unfold gap;fun_prop
  have hh:=hc.continuousAt.tendsto.comp h
  change Tendsto (fun n=>gap (S n) G) atTop (𝓝 (gap G G)) at hh
  rwa [show gap G G=0 by simp [gap]] at hh

theorem limit_floor {S : ℕ→Full (Fin 2)} {G : Full (Fin 2)} {lo : ℝ} (h : Tendsto S atTop (𝓝 G)) (hf : ∀n,floorBound (S n) lo) :
    floorBound G lo := by
  intro x
  have hc : Continuous (fun M=>quadratic (indexed M) x):=by unfold quadratic indexed;fun_prop
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hc.continuousAt.tendsto.comp h) (fun n=>hf n x)

theorem true_floor {G S P : Full (Fin 2)} {b η : ℝ} (hη : 0≤η) (hG : (S-b•G).PosSemidef) (hP : ((1+η)•P-S).PosSemidef) :
    (P-(b/(1+η))•G).PosSemidef := by
  have he : 0<1+η:=by linarith
  have hh:=(hP.add hG).smul (inv_nonneg.mpr he.le)
  rw [sub_add_sub_cancel,smul_sub,smul_smul,smul_smul,inv_mul_cancel₀ he.ne',one_smul,← div_eq_inv_mul] at hh
  exact hh

theorem relative_abs {d : ℕ} {p q : StudyDesign d} {η : ℝ} (h : RelativeShape p.factor q.factor η) :
    RelativeShape p.factor q.factor |η| := by
  intro x
  have hv:=h x
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith [le_abs_self η]) (sq_nonneg _)).trans hv.1,
    hv.2.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self η]) (sq_nonneg _))⟩

end
end ConfidenceBalls.Raw.Registry
