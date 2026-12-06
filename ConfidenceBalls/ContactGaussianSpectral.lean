module

public import ConfidenceBalls.ContactGaussianTilt

/-! Spectral coordinates of a signed Gaussian quadratic score. A single
nonzero eigencomponent supplies a bounded density, regardless of the signs or
multiplicities of the other eigenvalues. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

theorem quadratic_factor {G A : Matrix ι ι ℝ} (hG : G.PosDef) (hA : A.IsSymm) (hne : A≠0) :
    ∃ B : Matrix ι ι ℝ, ∃ v : ι→ℝ, ∃ j : ι,
    B*Bᵀ=G ∧ Bᵀ*A*B=diagonal v ∧ v j≠0 := by
  obtain ⟨F,hd,hF⟩:=factor_of_posDef hG
  let K:=Fᵀ*A*F
  have hK : K.IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    change (Fᵀ*A*F)ᵀ=Fᵀ*A*F
    rw [transpose_mul,transpose_mul,transpose_transpose,hA.eq,Matrix.mul_assoc]
  let U : Matrix ι ι ℝ:=hK.eigenvectorUnitary
  have hL : Uᵀ*U=1 := by
    simpa only [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hK.eigenvectorUnitary
  have hR : U*Uᵀ=1 := by
    simpa only [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      (show U*star U=1 from Unitary.coe_mul_star_self hK.eigenvectorUnitary)
  have he : K=U*diagonal hK.eigenvalues*Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id,Function.id_comp] using hK.spectral_theorem
  have hn : ∃j,hK.eigenvalues j≠0 := by
    by_contra! h
    have hz : hK.eigenvalues=0 := funext h
    rw [hz,show diagonal (0 : ι→ℝ) =0 from diagonal_zero, mul_zero,zero_mul] at he
    have hh:=congrArg (fun Z : Matrix ι ι ℝ=>F⁻¹ᵀ*Z*F⁻¹) he
    change F⁻¹ᵀ*(Fᵀ*A*F)*F⁻¹=F⁻¹ᵀ*0*F⁻¹ at hh
    have hf : F*F⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)
    simp only [← Matrix.mul_assoc,← transpose_mul,hf,transpose_one,one_mul,mul_zero,zero_mul] at hh
    rw [Matrix.mul_assoc,hf,mul_one] at hh
    exact hne hh
  obtain ⟨j,hj⟩:=hn
  refine ⟨F*U,hK.eigenvalues,j,?_,?_,hj⟩
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U,hR,one_mul,hF]
  · calc
      _ = Uᵀ*K*U := by dsimp [K];simp only [transpose_mul,Matrix.mul_assoc]
      _ = Uᵀ*(U*diagonal hK.eigenvalues*Uᵀ)*U := congrArg (fun Z=>Uᵀ*Z*U) he
      _ = _ := by simp only [← Matrix.mul_assoc,hL,one_mul];rw [Matrix.mul_assoc,hL,Matrix.mul_one]

theorem transpose_white :
    MeasurePreserving (fun Z : ι→ρ→ℝ=>fun r i=>Z i r)
      (rows ι (1:Matrix ρ ρ ℝ)) (rows ρ (1:Matrix ι ι ℝ)) := by
  have hp:=measurePreserving_piCongrLeft (fun _ : ρ×ι=>gaussianReal 0 1) (Equiv.prodComm ι ρ)
  have h:=unflatten_white.comp (hp.comp (flatten_white (ρ := ι) (ι := ρ)))
  exact h

theorem centered_score_law {G A B : Matrix ι ι ℝ} {v : ι→ℝ}
    (hB : B*Bᵀ=G) (he : Bᵀ*A*B=diagonal v) :
    (rows ρ G).map (rawScore A) =
      (rows ι (1:Matrix ρ ρ ℝ)).map (fun Z=>∑j,v j*GaussianNorm.normSq (Z j)) := by
  have hc:=color_rows (ρ := ρ) B
  rw [hB] at hc
  have h:=hc.comp (transpose_white (ρ := ρ) (ι := ι))
  rw [← h.map_eq,Measure.map_map (measurable_rawScore A) h.measurable]
  congr 1;funext Z
  change (∑r,Gram.loss A (B *ᵥ fun j=>Z j r))=_
  simp_rw [loss_factor,he]
  simp only [Gram.loss,mulVec_diagonal,dotProduct,GaussianNorm.normSq,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun r _=>by ring

theorem central_score_domination {G A B : Matrix ι ι ℝ} {v : ι→ℝ} {j : ι}
    (hB : B*Bᵀ=G) (he : Bᵀ*A*B=diagonal v) (hj : v j≠0) [Nonempty ρ]
    {c L : ℝ} (hc : 0<c) (hL : 0<L) (hd : c*L≤((Fintype.card ρ:ℝ)-2)/2) :
    (rows ρ G).map (rawScore A) ≤ ENNReal.ofReal ((1/(2*|v j|)*exp 1/√c)/√L) • volume := by
  let μ:=rows ι (1:Matrix ρ ρ ℝ)
  let f (i : ι) (Z : ι→ρ→ℝ):=v i*GaussianNorm.normSq (Z i)
  have hf i : Measurable (f i) := by unfold f GaussianNorm.normSq;fun_prop
  have hi : iIndepFun f μ := iIndepFun_pi (μ := fun _=>row (1:Matrix ρ ρ ℝ))
    (X := fun i z=>v i*GaussianNorm.normSq z) (fun i=>(show Measurable (fun z : ρ→ℝ=>v i * GaussianNorm.normSq z) by unfold GaussianNorm.normSq;fun_prop).aemeasurable)
  let S:=Finset.univ.erase j
  have hn:=hi.indepFun_finsetSum_of_notMem hf (s := S) (i := j) (show j∉S by simp [S])
  let rate:=1/(2*|v j|)
  have hr : 0<rate := by dsimp [rate];exact div_pos zero_lt_one (mul_pos (by norm_num) (abs_pos.mpr hj))
  have hk : μ.map (f j)=gammaMeasure ((Fintype.card ρ:ℝ)/2) rate ∨
      μ.map (f j)=(gammaMeasure ((Fintype.card ρ:ℝ)/2) rate).map Neg.neg := by
    have hp := measurePreserving_eval (fun _ : ι=>row (1:Matrix ρ ρ ℝ)) j
    have hm : μ.map (f j)=(noiseLaw ρ).map (fun x=>v j*GaussianNorm.normSq x) := by
      rw [← row_white,← hp.map_eq,Measure.map_map (by unfold GaussianNorm.normSq;fun_prop) hp.measurable]
      rfl
    rw [hm,noiseLaw]
    rcases lt_or_gt_of_ne hj with hj | hj
    · right
      rw [show (fun x : ρ→ℝ=>v j*GaussianNorm.normSq x) =
        Neg.neg ∘ (fun x : ρ→ℝ=>|v j| * GaussianNorm.normSq x) by funext x;simp [abs_of_neg hj]]
      rw [← Measure.map_map (by fun_prop) (by unfold GaussianNorm.normSq;fun_prop),gaussian_squares_law _ (abs_pos.mpr hj.ne)]
    · left
      simpa [rate,abs_of_pos hj] using gaussian_squares_law ρ hj
  have ha := signedChiSquareSumDomination μ (noise := ∑i ∈ S,f i) (kernel := f j)
    (by fun_prop) (hf _) hn (d := Fintype.card ρ+1) hr hc hL (by simp;linarith) (by simpa using hk)
  rw [centered_score_law hB he]
  convert ha using 2
  funext Z
  change (∑i,f i Z)= (∑i∈S,f i) Z+f j Z
  simp only [Finset.sum_apply]
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm

end
end ConfidenceBalls.Contact
