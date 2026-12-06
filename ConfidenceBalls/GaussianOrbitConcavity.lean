module

public import ConfidenceBalls.GaussianAnchorEquality
public import ConfidenceBalls.GaussianLabelInterpolation

/-! The squared-radius profile is concave in the entire bias Gram. In
one diagnostic column it is strictly increasing whenever that diagnostic
correlates with the anchor. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem diagnostic_mix {τ a b : ℝ} (hτ : 0<τ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1)
    {H K B D : Matrix ι ι ℝ} (hs : diagnosticAccept τ 1 H B) (hk : diagnosticAccept τ 1 K D) :
    diagnosticAccept τ 1 (a•H+b•K) (a•B+b•D) := by
  obtain ⟨T,Y,M,hT,hY,hM,hw⟩:=hs
  obtain ⟨U,Z,N,hU,hZ,hN,hu⟩:=hk
  change Yᵀ*Y+T=H at hY
  change Zᵀ*Z+U=K at hZ
  change Mᵀ*M=B at hM
  change Nᵀ*N=D at hN
  apply diagnostic_of_orbit (η:=(ι⊕ι)⊕(ι⊕ι))
  refine ⟨a•T+b•U,combineFactors a b Y Z,combineFactors a b M N,mix_posdef hT hU ha hb hab,?_,?_,?_⟩
  · rw [combine_gram ha hb,← hY,← hZ,smul_add,smul_add];abel
  · rw [combine_gram ha hb,hM,hN]
  · rw [combine_displacements ha hb,white_energy,white_energy]
    have h₁:=mul_le_mul_of_nonneg_left hw ha
    have h₂:=mul_le_mul_of_nonneg_left hu hb
    have h₃:=cost_mix (G:=(1:Matrix ι ι ℝ)) hT hU hτ ha hb hab
    linarith only [h₁,h₂,h₃,hab]

theorem configuration_concave {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1)
    {τ a b : ℝ} (hτ : 0<τ) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1)
    {B D : Matrix ι ι ℝ} (hB : B.PosSemidef) (hD : D.PosSemidef) :
    a*configurationValue G τ B+b*configurationValue G τ D≤configurationValue G τ (a•B+b•D) := by
  obtain ⟨⟨S,hs,hd,he⟩,_⟩:=attained_configuration hG hwhite hτ hB
  obtain ⟨⟨V,hv,hk,hf⟩,_⟩:=attained_configuration hG hwhite hτ hD
  have pos (X : Full ι) (h : jointAccept (anchorOnly ι) G τ 1 X) : X.PosDef:=by
    obtain ⟨T,hT,hi,_⟩:=h;simpa only [add_sub_cancel] using hT.add_posSemidef hi
  have hS:=pos S hs
  have hV:=pos V hv
  let W:=a•S+b•V
  have hW : W.PosDef:=mix_posdef hS hV ha hb hab
  have hJ : jointAccept (anchorOnly ι) G τ 1 W:=by
    simpa only [mul_one,hab,W] using joint_mix_cost _ G hτ hs hv ha hb hab
  have hdom : diagnosticAccept τ 1 (diag W) (a•B+b•D):=diagnostic_mix hτ ha hb hab hd hk
  let w:=Fiber.center (diag W) (pt W)
  have heq:=Fiber.attains (hW.submatrix (Option.some_injective ι)) (pt W)
  change Fiber.loss (diag W) (pt W) w=Fiber.value (diag W) (pt W) at heq
  rw [fiber_loss hW.isHermitian.isSymm] at heq
  have hs₀:=Fiber.lower (hS.submatrix (Option.some_injective ι)) (pt S) w
  have hv₀:=Fiber.lower (hV.submatrix (Option.some_injective ι)) (pt V) w
  change Fiber.value (diag S) (pt S)≤Fiber.loss (diag S) (pt S) w at hs₀
  change Fiber.value (diag V) (pt V)≤Fiber.loss (diag V) (pt V) w at hv₀
  rw [fiber_loss hS.isHermitian.isSymm,he] at hs₀
  rw [fiber_loss hV.isHermitian.isSymm,hf] at hv₀
  have hlin : Gram.loss W (weights w)=a*Gram.loss S (weights w)+b*Gram.loss V (weights w):=by
    simp only [W,Gram.loss,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  have hbound:=le_csSup ⟨_,configuration_bounded hG hτ (a•B+b•D)⟩
    (mem_insert_of_mem _ (show Fiber.value (diag W) (pt W)∈configurationValues G τ (a•B+b•D) from ⟨W,hJ,hdom,rfl⟩))
  exact (add_le_add (mul_le_mul_of_nonneg_left hs₀ ha) (mul_le_mul_of_nonneg_left hv₀ hb)).trans
    ((hlin.symm.trans heq).le.trans hbound)

theorem scalar_strictMono {G : Full Unit} (hG : G.PosDef) (hwhite : diag G=1)
    (hk : G (some ()) none≠0) {τ : ℝ} (hτ : 0<τ) :
    StrictMonoOn (fun b=>configurationValue G τ (oneGram b)) (Ici (0:ℝ)) := by
  intro x hx y _ hxy
  let f (z : ℝ):=configurationValue G τ (oneGram z)
  have he:=finite_scalar_strict hG hwhite hk hτ hx
  obtain ⟨z,hz,hfz⟩:=((eventually_gt_atTop y).and ((scalar_profile_at_infinity hG hwhite hτ).eventually (lt_mem_nhds he))).exists
  have hzx : 0<z-x:=sub_pos.mpr (hxy.trans hz)
  let a:=(z-y)/(z-x)
  let b:=(y-x)/(z-x)
  have ha : 0<a:=div_pos (sub_pos.mpr hz) hzx
  have hb : 0<b:=div_pos (sub_pos.mpr hxy) hzx
  have hab : a+b=1:=by dsimp only [a,b];field_simp;ring
  have hy : a*x+b*z=y:=by dsimp only [a,b];field_simp;ring
  have hm : a•oneGram x+b•oneGram z=oneGram y:=by ext i j;cases i;cases j;simpa [oneGram] using hy
  have hD : 0≤z:=(show 0≤x from hx).trans (hxy.trans hz).le
  have hc:=configuration_concave hG hwhite hτ ha.le hb.le hab
    (show (oneGram x).PosSemidef from Matrix.PosSemidef.diagonal (fun _=>hx))
    (show (oneGram z).PosSemidef from Matrix.PosSemidef.diagonal (fun _=>hD))
  rw [hm] at hc
  change f x<f z at hfz
  change a*f x+b*f z≤f y at hc
  change f x<f y
  have hgain:=mul_pos hb (sub_pos.mpr hfz)
  nlinarith only [hc,hgain,congrArg (fun u : ℝ=>u*f x) hab]

end
end ConfidenceBalls.MultiFace
