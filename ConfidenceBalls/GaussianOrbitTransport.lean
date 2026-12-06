module

public import ConfidenceBalls.GaussianOrbitBasis
public import ConfidenceBalls.OrbitPadding

/-! Exact mean factors can be transported along any converging sequence of
positive semidefinite Grams, even when the limit is singular. One fixed
orthogonal change of row coordinates aligns padded principal square roots. -/

@[expose] public section

namespace ConfidenceBalls.MultiGaussian

open Set Real Matrix Filter TraceGaussian
open scoped RealInnerProductSpace Topology MatrixOrder

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

private theorem align_linear {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] (f g : W→ₗ[ℝ]V)
    (hn : ∀x,‖f x‖=‖g x‖) : ∃ U : V→ₗᵢ[ℝ]V, ∀x,U (f x)=g x := by
  let S:=LinearMap.range f
  let pick (y : S):=y.2.choose
  have hp (y : S) : f (pick y)=y.val:=y.2.choose_spec
  have respects (x y : W) (he : f x=f y) : g x=g y := by
    have hh:=hn (x-y)
    rw [map_sub,map_sub,he,sub_self,norm_zero,eq_comm,norm_eq_zero,sub_eq_zero] at hh
    exact hh
  let t : S→ₗ[ℝ]V :=
    { toFun :=fun y=>g (pick y)
      map_add' :=fun x y=>by rw [← map_add];apply respects;rw [hp,map_add,hp,hp];rfl
      map_smul' :=fun a y=>by change g (pick (a•y))=a•g (pick y);rw [← map_smul];apply respects;rw [hp,map_smul,hp];rfl }
  let u : S→ₗᵢ[ℝ]V :=
    { toLinearMap :=t
      norm_map' :=fun y=>by change ‖g (pick y)‖=‖y.val‖;rw [← hn,hp] }
  refine ⟨u.extend,fun x=>?_⟩
  let y : S:=⟨f x,LinearMap.mem_range_self _ x⟩
  change u.extend y.val=g x
  rw [LinearIsometry.extend_apply]
  exact respects _ _ (hp y)

def turnFactor (u : E η→ₗᵢ[ℝ]E η) (M : Matrix η ι ℝ) : Matrix η ι ℝ :=
  fun i j=>u (WithLp.toLp 2 (fun r=>M r j)) i

omit [Fintype ι] [DecidableEq ι] [DecidableEq η] in
theorem turnFactor_gram (u : E η→ₗᵢ[ℝ]E η) (M : Matrix η ι ℝ) :
    (turnFactor u M)ᵀ*turnFactor u M=Mᵀ*M := by
  ext i j
  let x:=WithLp.toLp 2 (fun r=>M r i)
  let y:=WithLp.toLp 2 (fun r=>M r j)
  change ⟪u y,u x⟫=⟪y,x⟫
  exact u.inner_map_map y x

omit [Fintype ι] [DecidableEq ι] [DecidableEq η] in
theorem continuous_turnFactor (u : E η→ₗᵢ[ℝ]E η) : Continuous (fun M : Matrix η ι ℝ=>turnFactor u M) := by
  unfold turnFactor
  fun_prop

omit [DecidableEq η] in
theorem align_factors {X Y : Matrix η ι ℝ} (he : Xᵀ*X=Yᵀ*Y) :
    ∃ u : E η→ₗᵢ[ℝ]E η,turnFactor u X=Y := by
  have normsq (A : Matrix η ι ℝ) (x : E ι) : ‖mat A x‖^2=Gram.loss (Aᵀ*A) (WithLp.ofLp x) := by
    rw [EuclideanSpace.real_norm_sq_eq,Gram.loss,← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec]
    simp [mat_apply,dotProduct,pow_two]
  have hn (x : E ι) : ‖mat X x‖=‖mat Y x‖ := by
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [normsq,normsq,he])
  obtain ⟨u,hu⟩:=align_linear (mat X).toLinearMap (mat Y).toLinearMap hn
  refine ⟨u,?_⟩
  ext i j
  let e : E ι:=WithLp.toLp 2 (Pi.single (M := fun _ : ι=>ℝ) j 1)
  have col (A : Matrix η ι ℝ) : mat A e=WithLp.toLp 2 (fun r=>A r j) := by
    ext r;simp [e,mat_apply,Matrix.mulVec_single]
  have hh : u (mat X e)=mat Y e:=hu e
  rw [col,col] at hh
  exact congrArg (fun z : E η=>z i) hh

end
end ConfidenceBalls.MultiGaussian
