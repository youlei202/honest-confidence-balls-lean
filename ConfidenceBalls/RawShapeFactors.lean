module

public import ConfidenceBalls.RawLinear
public import ConfidenceBalls.RawObserved
public import ConfidenceBalls.RawGaussianShape

/-! Quadratic calibration errors for a physical covariance factor and a
pilot factor control both conditional whitening and comparison back
to the true Gaussian, even for noncommuting factors. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set TraceGaussian
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

def RelativeShape {d : ℕ} (F A : V d≃L[ℝ] V d) (ε : ℝ) : Prop :=
  ∀u : V d, (1-ε)*‖F.toContinuousLinearMap.adjoint u‖^2≤‖A.toContinuousLinearMap.adjoint u‖^2 ∧
    ‖A.toContinuousLinearMap.adjoint u‖^2≤(1+ε)*‖F.toContinuousLinearMap.adjoint u‖^2

theorem undo_adjoint {d : ℕ} (F : V d≃L[ℝ] V d) (u : V d) :
    F.toContinuousLinearMap.adjoint (F.symm.toContinuousLinearMap.adjoint u)=u := by
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
  simp

theorem relative_near {d : ℕ} {F A : V d≃L[ℝ] V d} {ε : ℝ} (h : RelativeShape F A ε) :
    NearIsometry (F.symm.toContinuousLinearMap.comp A.toContinuousLinearMap) ε := by
  intro u
  have H := h (F.symm.toContinuousLinearMap.adjoint u)
  rw [undo_adjoint] at H
  simpa only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply] using H

theorem relative_reverse {d : ℕ} {F A : V d≃L[ℝ] V d} {ε : ℝ} (hε : 0≤ε) (hε' : ε≤1/2) (h : RelativeShape F A ε) :
    RelativeShape A F (2*ε) := by
  intro u
  let x := ‖F.toContinuousLinearMap.adjoint u‖^2
  let y := ‖A.toContinuousLinearMap.adjoint u‖^2
  obtain ⟨hl,hu⟩ := h u
  change (1-ε)*x≤y at hl
  change y≤(1+ε)*x at hu
  have hx : 0≤x := sq_nonneg _
  have hx' := mul_nonneg (mul_nonneg hε hε) hx
  have hh₁ := mul_le_mul_of_nonneg_left hu (by linarith only [hε'] : 0≤1-2*ε)
  have hh₂ := mul_le_mul_of_nonneg_left hl (by positivity : 0≤1+2*ε)
  constructor
  · change (1-2*ε)*y≤x
    nlinarith only [hh₁,hx',mul_nonneg hε hx]
  · change x≤(1+2*ε)*y
    nlinarith only [hh₂,mul_nonneg (mul_nonneg (by linarith only [hε'] : 0≤1-2*ε) hε) hx]

theorem near_unit_bound {d : ℕ} {A : V d→L[ℝ] V d} {η : ℝ} (hη : η≤1) (h : NearIsometry A η) {u : V d} (hu : ‖u‖=1) :
    ‖A.adjoint u‖≤2 := by
  have H := (h u).2
  rw [hu,one_pow,mul_one] at H
  nlinarith only [H,hη,sq_nonneg (‖A.adjoint u‖-1)]

theorem near_gaussian {d : ℕ} (A : V d→L[ℝ] V d) {ε D L : ℝ} (hA : NearIsometry A ε)
    (hD : 0≤D) (hL : 0<L) (hd : (d:ℝ)≤D*L) (hε : 0≤ε) (hε' : ε≤1/2)
    {E : Set (V d)} (hE : MeasurableSet E) :
    (stdGaussian (V d)).map A E≤ENNReal.ofReal (exp (shapeCost D*L*ε))*stdGaussian (V d) E+
      ENNReal.ofReal (exp (2*d*ε-5*L)) := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.toEuclideanLin.symm A.toLinearMap
  have hM : mat M=A := by
    apply ContinuousLinearMap.ext
    intro x
    change M.toEuclideanLin x=A x
    rw [show M.toEuclideanLin = A.toLinearMap from Matrix.toEuclideanLin.apply_symm_apply A.toLinearMap]
    rfl
  have hadj (x : V d) : mat Mᵀ x=A.adjoint x := by
    apply ext_inner_left ℝ
    intro y
    rw [← inner_mat,← hM,ContinuousLinearMap.adjoint_inner_right]
  let C := M*Mᵀ
  have hC : C.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose M
  have hquadratic (x : V d) : ⟪x,mat C x⟫=‖A.adjoint x‖^2 := by
    rw [show C=M*Mᵀ from rfl,mat_mul,real_inner_comm,inner_mat,real_inner_self_eq_norm_sq,hadj]
  have hev (i : Fin d) : 1-ε≤hC.isHermitian.eigenvalues i ∧ hC.isHermitian.eigenvalues i≤1+ε := by
    let x := hC.isHermitian.eigenvectorBasis i
    have he : mat C x=hC.isHermitian.eigenvalues i • x := congrArg (WithLp.toLp 2) (hC.isHermitian.mulVec_eigenvectorBasis i)
    have h1 : ‖x‖=1 := hC.isHermitian.eigenvectorBasis.norm_eq_one i
    have H := hA x
    rw [← hquadratic,he,real_inner_smul_right,real_inner_self_eq_norm_sq,h1] at H
    simpa only [one_pow,mul_one] using H
  have hmap := (unit_linear_image M 0).map_eq
  rw [map_zero,multivariateGaussian_zero_one,hM] at hmap
  rw [hmap]
  exact gaussian_shape_compare hC hD hL hd hε hε' (fun i => (hev i).1) (fun i => (hev i).2) hE

theorem compare_factor_reference {d : ℕ} {F A : V d≃L[ℝ] V d} {ε D L : ℝ} (h : RelativeShape F A ε)
    (hD : 0≤D) (hL : 0<L) (hd : (d:ℝ)≤D*L) (hε : 0≤ε) (hε' : ε≤1/2)
    (m : V d) (n : ℕ) {E : Set (V d)} (hE : MeasurableSet E) :
    physicalReference m A.toContinuousLinearMap n E≤ENNReal.ofReal (exp (shapeCost D*L*ε))*physicalReference m F.toContinuousLinearMap n E+
      ENNReal.ofReal (exp (2*d*ε-5*L)) := by
  let B := F.symm.toContinuousLinearMap.comp A.toContinuousLinearMap
  let f (z : V d) := m+(1/√(n:ℝ)) • F z
  have hf : Measurable f := by dsimp [f];fun_prop
  have he : physicalReference m A.toContinuousLinearMap n=((stdGaussian (V d)).map B).map f := by
    rw [Measure.map_map hf B.measurable,physicalReference]
    congr 1;funext x;dsimp [f,B];rw [F.apply_symm_apply]
  have H := near_gaussian B (relative_near h) hD hL hd hε hε' (hE.preimage hf)
  rw [he,Measure.map_apply hf hE]
  change _≤_*((stdGaussian (V d)).map f) E+_
  rw [Measure.map_apply hf hE]
  exact H

end
end ConfidenceBalls.Raw
