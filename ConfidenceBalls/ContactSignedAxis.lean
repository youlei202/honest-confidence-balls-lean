module

public import ConfidenceBalls.SingleUpperPivots
public import ConfidenceBalls.ContactChiDensity

/-! Signed coordinate along a prescribed vector and perpendicular
squared length under the ordinary product Gaussian law. The axis is
fixed only after conditioning on the other column. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory SingleUpper
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

def axialCoordinates {k : ℕ} (u x : Fin k→ℝ) : ℝ×ℝ :=
  (u ⬝ᵥ x /√(GaussianNorm.normSq u),GaussianNorm.normSq x-(u ⬝ᵥ x /√(GaussianNorm.normSq u))^2)

def axialLaw (k : ℕ):=(gaussianReal 0 1).prod (gammaMeasure ((k:ℝ)/2) (1/2))

theorem signed_axis_law {k : ℕ} [NeZero k] (u : Fin (k+1)→ℝ) (hu : 0<GaussianNorm.normSq u) :
    (GaussianNorm.law (0 : Fin (k+1)→ℝ)).map (axialCoordinates u)=axialLaw k := by
  let v : Vec (k+1):=WithLp.toLp 2 u
  let w : Vec (k+1):=EuclideanSpace.single 0 ‖v‖
  have hw : ‖v‖=‖w‖:=by dsimp only [w,EuclideanSpace.single];simp
  let e:=(ℝ ∙ (v-w))ᗮ.reflection
  have ev : e v=w:=Submodule.reflection_sub hw
  have hn : ‖v‖^2=GaussianNorm.normSq u:=EuclideanSpace.real_norm_sq_eq v
  have hv : 0<‖v‖:=by nlinarith only [hn,hu,norm_nonneg v]
  have hs : √(GaussianNorm.normSq u)=‖v‖:=by rw [←hn,sqrt_sq (norm_nonneg v)]
  let f (z : Vec (k+1)) : ℝ×ℝ:=(z 0,∑j : Fin k,(z j.succ)^2)
  have mf : Measurable f:=by unfold f;fun_prop
  have ma : Measurable (WithLp.toLp 2 : (Fin (k+1)→ℝ)→Vec (k+1)):=by fun_prop
  have he (x : Fin (k+1)→ℝ) : axialCoordinates u x=f (e (WithLp.toLp 2 x)):=by
    let z : Vec (k+1):=WithLp.toLp 2 x
    have hh:=e.inner_map_map z v
    rw [ev] at hh
    change ⟪e z,EuclideanSpace.single 0 ‖v‖⟫=⟪z,v⟫ at hh
    rw [EuclideanSpace.inner_single_right] at hh
    simp only [starRingEnd_apply,star_trivial] at hh
    have hz : u ⬝ᵥ x/√(GaussianNorm.normSq u)=e z 0 := by
      rw [hs,div_eq_iff hv.ne']
      exact hh.symm.trans (mul_comm ..)
    apply Prod.ext
    · exact hz
    · change GaussianNorm.normSq x-(u ⬝ᵥ x/√(GaussianNorm.normSq u))^2=∑j : Fin k,(e z j.succ)^2
      rw [hz,← show ‖z‖^2=GaussianNorm.normSq x from EuclideanSpace.real_norm_sq_eq z,← e.norm_map z,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
      simp
  let h:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1)=>ℝ) 0
  have hm : MeasurePreserving h (GaussianNorm.law (0 : Fin (k+1)→ℝ)) (SingleUpper.splitLaw k):=
    measurePreserving_piFinSuccAbove (fun _=>gaussianReal 0 1) 0
  let g (p : ℝ×(Fin k→ℝ)) : ℝ×ℝ := (p.1,GaussianNorm.normSq p.2)
  have mg : Measurable g:=by unfold g GaussianNorm.normSq;fun_prop
  have hchi : MeasurePreserving GaussianNorm.normSq (GaussianNorm.law (0:Fin k→ℝ)) (gammaMeasure ((k:ℝ)/2) (1/2)):=by
    refine ⟨by unfold GaussianNorm.normSq;fun_prop,?_⟩
    simpa only [one_mul,mul_one,Fintype.card_fin] using gaussian_squares_law (Fin k) (q:=1) zero_lt_one
  have hfg : (stdGaussian (Vec (k+1))).map f=(SingleUpper.splitLaw k).map g:=by
    rw [←normal_zero,normal,←hm.map_eq,Measure.map_map mf ma,Measure.map_map mg hm.measurable]
    rfl
  calc
    _=((GaussianNorm.law (0:Fin (k+1)→ℝ)).map (WithLp.toLp 2)).map (f ∘ e) := by
      rw [Measure.map_map (mf.comp e.continuous.measurable) ma];congr 1;funext x;exact he x
    _=(stdGaussian (Vec (k+1))).map (f ∘ e):=by rw [show (GaussianNorm.law (0:Fin (k+1)→ℝ)).map (WithLp.toLp 2)=stdGaussian (Vec (k+1)) from normal_zero _]
    _=(SingleUpper.splitLaw k).map g:=by rw [←Measure.map_map mf e.continuous.measurable,stdGaussian_map e,hfg]
    _=axialLaw k:=(MeasurePreserving.prod (MeasurePreserving.id (gaussianReal 0 1)) hchi).map_eq

end
end ConfidenceBalls.Contact
