module

public import ConfidenceBalls.ContactJumpRegistryLift
public import ConfidenceBalls.ContactJumpRate
public import ConfidenceBalls.WorkedDesign

/-! The continuous full-Gram selection agrees with the rationally
certified near-contact lifts at the worked design. -/

@[expose] public section

namespace ConfidenceBalls.Worked

open Matrix Set Real Filter MultiGaussian MultiFace TraceGaussian Contact Contact.Peak Contact.Diagnostic Contact.Diagnostic.Lift
open scoped Matrix Topology

noncomputable section

def exampleR (i : Option (Fin 2)) : Fin 2→ℝ := i.elim ![-a₁,-a₂] (fun j=>Pi.single j 1)

private theorem projected_noise : registryRows*noise*registryRowsᵀ=Peak.C := (registry_project _).trans (numbered_diag _)

local macro "numeric_entries" : tactic => `(tactic|
  norm_num [registryRows,MultiFace.selectRows,noise,numbered,Peak.G,sym3,Matrix.mul_apply,Matrix.transpose_apply,
    Fintype.sum_option,Fin.sum_univ_two,exampleR,a₁,a₂,s,Pi.single_apply,Matrix.one_apply])

theorem example_weights : extendWeight noise registryRows=exampleR := by
  rw [extendWeight,projected_noise,diagPrecision]
  ext i j
  fin_cases i <;> fin_cases j <;> numeric_entries

private def exampleE (x y : Option (Fin 2)) : ℝ := x.elim (y.elim 1 ![a₁,a₂]) (fun _=>0)

private theorem example_noise : extendNoise noise registryRows=exampleE := by
  rw [extendNoise,example_weights]
  ext i j
  change (1:Full (Fin 2)) i j-(∑k : Fin 2,exampleR i k*registryRows k j)=exampleE i j
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two,exampleR,registryRows,MultiFace.selectRows,exampleE,Pi.single_apply,Matrix.one_apply]

private theorem example_residual :
    extendNoise noise registryRows*noise*(extendNoise noise registryRows)ᵀ=numbered (sym3 s 0 0 0 0 0) := by
  rw [example_noise]
  ext i j
  change (∑k : Option (Fin 2),(∑l : Option (Fin 2),exampleE i l*noise l k)*exampleE j k)=numbered (sym3 s 0 0 0 0 0) i j
  fin_cases i <;> fin_cases j <;> norm_num [Fintype.sum_option,Fin.sum_univ_two,exampleE,noise,numbered,Peak.G,sym3,s,a₁,a₂]

theorem example_central (H : Sym) : centralExtension noise registryRows 1 H.mat=numbered (centralFull H) := by
  rw [centralExtension,example_residual,example_weights,one_smul]
  ext i j
  change numbered (sym3 s 0 0 0 0 0) i j+(∑k : Fin 2,(∑l : Fin 2,exampleR i l*H.mat l k)*exampleR j k)=numbered (centralFull H) i j
  fin_cases i <;> fin_cases j <;> norm_num [numbered,centralFull,sym3,exampleR,Fin.sum_univ_two,Sym.mat,Pi.single_apply,form] <;> ring

private theorem height_vec (H : Sym) (f : Bool) : H.mat*ᵥ(Peak.C⁻¹*ᵥregistry (coord f))=![vx H f,vy H f] := by
  rw [(design_cols f).1]
  ext i
  fin_cases i <;> simp [vx,vy,Sym.mat,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem example_signal (H : Sym) (f : Bool) : signal Peak.C H.mat (registry (coord f))=Diagnostic.z H f := by
  rw [signal,(design_cols f).1,sym_energy]
  rfl

theorem example_free {H : Sym} (hp : H.Pos) {f : Bool} (hr : 1<r H f) :
    let b:=freeLength 1 Peak.C H.mat (registry (coord f))
    b=mass H f*(r H f)^2 ∧ rankRoot 1 b Peak.C H.mat (registry (coord f))=r H f := by
  have hh : 0<colDiag f := by cases f <;> norm_num [colDiag,Diagnostic.precision]
  have hz:=column_energy hp f
  have hr' := zero_lt_one.trans hr
  have hz₀ : colDiag f<Diagnostic.z H f := (one_lt_div hh).mp hr
  let b:=freeLength 1 Peak.C H.mat (registry (coord f))
  have hb : b=(Diagnostic.z H f-colDiag f)/(colDiag f)^2 := by
    simp only [b,freeLength,example_signal,(design_cols f).2,one_mul,max_eq_right (div_nonneg (sub_nonneg.mpr hz₀.le) (sq_nonneg _))]
  have e₁ : b=mass H f*(r H f)^2 := by rw [hb];unfold mass t r;field_simp [hz.ne',hh.ne']
  have he : (r H f)^2=1*r H f+b*Diagnostic.z H f := by rw [hb];unfold r;field_simp [hh.ne'];ring
  have hroot:=positiveRoot_spec zero_lt_one (show 0≤b from le_max_left ..) hz.le
  let k:=positiveRoot 1 b (Diagnostic.z H f)
  have hk : 0<k := hroot.1
  have hk' : k^2=1*k+b*Diagnostic.z H f := hroot.2
  have approx : (k-r H f)*(k+r H f-1)=0 := by linear_combination hk'-he
  have exact' := sub_eq_zero.mp ((mul_eq_zero.mp approx).resolve_right (by linarith only [hk,hr]))
  refine ⟨e₁,?_⟩
  rw [rankRoot,example_signal]
  exact exact'

theorem example_witness {H : Sym} (hp : H.Pos) (f : Bool) (hr : 1<r H f) :
    registryWitness 1 noise H.mat (coord f)=numbered (joint H f) := by
  let b:=freeLength 1 Peak.C H.mat (registry (coord f))
  let q:=witnessMean Peak.C H.mat 1 b (registry (coord f))
  have pos := zero_lt_one.trans hr
  obtain ⟨hB,hk⟩:=example_free hp hr
  change b=mass H f*(r H f)^2 at hB
  have hq : q=(r H f)⁻¹ • ![vx H f,vy H f] := by
    unfold q witnessMean
    rw [hk,height_vec]
  have hT : H.mat-spike b q=(remainder H f).mat := by
    rw [hB,hq]
    ext i j;fin_cases i <;> fin_cases j <;> simp [spike,remainder,Sym.mat,Matrix.vecMulVec] <;> field_simp [pos.ne']
  have hu : exampleR*ᵥ(q-registry (coord f))+registryMean (coord f)=
      (r H f)⁻¹ • (fun j=>Diagnostic.Lift.row H f (index j)) := by
    have cfg : registry (coord f)=(if f then ![(0:ℝ),1] else ![1,0]) := by
      ext i;cases f <;> fin_cases i <;> norm_num [registry,coord,Pi.single_apply]
    rw [hq,cfg]
    ext j
    cases f <;> fin_cases j <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,registryMean,registry,coord,exampleR,Diagnostic.Lift.row,
      coef,Pi.single_apply,Matrix.vecHead,Matrix.vecTail] <;> field_simp [pos.ne'] <;> ring
  have hsp : spike b ((r H f)⁻¹ • (fun j=>Diagnostic.Lift.row H f (index j)))=numbered (residual H f) := by
    rw [hB]
    ext i j
    simp [spike,numbered,Diagnostic.Lift.residual,Matrix.vecMulVec]
    field_simp [pos.ne']
  unfold registryWitness witnessGram
  rw [projected_noise,show MultiFace.diag noise=Peak.C from numbered_diag _,example_weights]
  change spike b (exampleR*ᵥ(q-registry (coord f))+registryMean (coord f))+centralExtension noise registryRows 1 (H.mat-spike b q)=_
  rw [hu,hT,hsp,example_central]
  ext i j;exact add_comm _ _

theorem base_contact_witness (f : Bool) :
    1.28<contactWitness 1 noise (coord f) (coord (!f)) := by
  let D:=MultiFace.diag noise
  let b:=squaredContact 1 D (coord f) (coord (!f))
  let M:=Contact.point 1 D (coord f) (coord (!f))
  have hd : D=Peak.C:=numbered_diag _
  have hs:=point_spec (noise_pos.submatrix (Option.some_injective (Fin 2))) zero_lt_one (coord f) (coord (!f)) (coord_ne f)
  obtain ⟨H,hp,hm⟩:=matrixCoversAll hs.1
  change H.mat=M at hm
  have hn : rankRate (Fin 2) 1 D (registry (coord f)) b M≤1:=hs.2.2.1
  have hc : freeRate (Fin 2) 1 D (registry (coord (!f))) M≤1:=hs.2.2.2
  rw [←hm,hd,nominal_gaussian (0:Fin 2) hp f (show 0≤b from hs.2.1)] at hn
  rw [←hm,hd,competing_gaussian (0:Fin 2) hp (!f)] at hc
  have he : b=(contact f)^2 := by dsimp only [b];rw [hd,matrix_contact]
  have near:=near_below_contact f
  have hh:=near_box f hp (show (nearLength f)^2≤b from he ▸ (sq_le_sq₀ near.1 (near.1.trans near.2.le)).mpr near.2.le) hn hc
  have hr (k : Bool) := (numerical_scale hp hh k).1
  have self := ((competingIsMinimum hp f).2 (mem_image_of_mem (nominal H f) (show b∈Ici (0:ℝ) from hs.2.1))).trans hn
  have other (k : Bool) : competing H k≤1 := by cases f <;> cases k <;> first | exact hc | exact self
  have hpos (k : Bool) : (joint H k).IsSymm := (Peak.Upper.closedFacePositive (lift_accept hp k (hr _) (other k))).isHermitian.isSymm
  change 1.28<registryMixture 1 noise M (coord f) (coord (!f))
  rw [registryMixture,←hm,example_witness hp f (hr f),example_witness hp (!f) (hr _),numbered_point (hpos f),numbered_point (hpos (!f))]
  have hh' := lower_near hp hh
  change 1.28<Fiber.value (diagnostic (joint H true)) ((1/2:ℝ) • anchor (joint H true)+(1-1/2:ℝ) • anchor (joint H false)) at hh'
  rw [joint_diag,show 1-1/2=(1/2:ℝ) by norm_num] at hh'
  cases f <;> first | exact hh' | simpa only [Bool.not_false,Bool.not_true,add_comm] using hh'

end
end ConfidenceBalls.Worked
