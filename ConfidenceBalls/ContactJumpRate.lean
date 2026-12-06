module

public import ConfidenceBalls.ContactMonotoneContinuous
public import ConfidenceBalls.ContactGaussianGeometry

/-! The two-dimensional angular rate used by the rational certificates
equals the shifted Gaussian factor optimization of the statistical model. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Diagnostic

open Matrix Real Set Peak MultiGaussian
open scoped Matrix Topology

noncomputable section

theorem design_diag_pd : C.PosDef := designPositive.2.submatrix (Fin.succ_injective 2)

private theorem sym_det (W : Sym) : W.mat.det=W.det := by simp [Sym.mat,Sym.det,Matrix.det_fin_two];ring

private theorem sym_inv (W : Sym) : W.mat⁻¹=(W.det)⁻¹ • W.adj.mat := by
  rw [Matrix.inv_def,sym_det,Ring.inverse_eq_inv',Matrix.adjugate_fin_two]
  rfl

theorem sym_energy (W : Sym) (x y : ℝ) : Gram.loss W.mat ![x,y]=form W x y := by
  simp [Gram.loss,Matrix.mulVec,dotProduct,Sym.mat,Fin.sum_univ_two,form];ring

theorem design_cols (f : Bool) : C⁻¹*ᵥregistry (coord f)=![colX f,colY f] ∧
    Gram.loss C⁻¹ (registry (coord f))=colDiag f := by
  rw [diagPrecision]
  cases f <;> constructor
  all_goals try (ext i;fin_cases i)
  all_goals norm_num [registry,coord,colX,colY,colDiag,precision,Gram.loss,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.single_apply,Matrix.cons_val]

theorem gaussian_plane (H : Sym) {W : Sym} (hw : W.Pos) (f : Bool) (B : ℝ) :
    (dualNormal C W.mat*H.mat).trace-(centralCoeff C W.mat⁻¹+B*biasCoeff C W.mat⁻¹ (registry (coord f)))=plane W H f B := by
  have hp := positiveMatrix hw
  have hu : IsUnit W.mat.det := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  have hc : C.det=covariance.det := by norm_num [C,diagnostic,G,sym3,covariance,Sym.det,Matrix.det_fin_two]
  have hcp : 0<covariance.det := by norm_num [covariance,Sym.det]
  have hcen : centralCoeff C W.mat⁻¹= -log (covariance.det*W.det)/2 := by
    rw [centralCoeff,Matrix.det_nonsing_inv,Ring.inverse_eq_inv',log_inv,sym_det,hc,log_mul hcp.ne' hw.2.ne'];ring
  have hbi : biasCoeff C W.mat⁻¹ (registry (coord f))= -slope W f := by
    let x := colX f
    let y := colY f
    rw [biasCoeff,tiltedMean,Matrix.nonsing_inv_nonsing_inv _ hu,(design_cols f).2,(design_cols f).1]
    have e : Gram.loss W.mat (W.mat⁻¹*ᵥ![x,y])=Gram.loss W.mat⁻¹ ![x,y] := by
      unfold Gram.loss;rw [Gram.solve hp,dotProduct_comm]
    change (Gram.loss W.mat (W.mat⁻¹*ᵥ![x,y])-colDiag f)/2=_
    rw [e,sym_inv]
    simp only [Gram.loss,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    change ((W.det)⁻¹*Gram.loss W.adj.mat ![x,y]-colDiag f)/2=_
    rw [sym_energy]
    unfold slope invForm
    dsimp only [x,y];ring
  have htr : (dualNormal C W.mat*H.mat).trace=(pairing precision H-pairing W H)/2 := by
    rw [dualNormal,Matrix.smul_mul,Matrix.trace_smul,Matrix.sub_mul,Matrix.trace_sub,traceTwo,traceTwo,diagPrecision]
    simp [pairing,precision,Sym.mat];ring
  rw [hcen,hbi,htr]
  unfold plane;ring

theorem nominal_gaussian {η : Type*} [Fintype η] [DecidableEq η] (a : η) {H : Sym} (hh : H.Pos) (f : Bool) {B : ℝ}
    (hb : 0≤B) : rankRate η 1 C (registry (coord f)) B H.mat=nominal H f B := by
  let e:=registry (coord f)
  let k:=positiveRoot 1 B (Gram.loss H.mat (C⁻¹*ᵥe))
  let W:=dualPrecision 1 B k H.mat (C⁻¹*ᵥe)
  have hH := positiveMatrix hh
  have ⟨hk,he⟩:=positiveRoot_spec zero_lt_one hb (Gram.loss_nonneg hH.posSemidef (C⁻¹*ᵥe))
  have hW : W.PosDef := dual_precision_pos zero_lt_one hb hk hH _
  obtain ⟨U,hu,hU⟩:=matrixCoversAll hW
  apply le_antisymm
  · have eqn := (rank_support_at a design_diag_pd hH zero_lt_one hb hk e he).1
    change rankRate η 1 C e B H.mat=(dualNormal C W*H.mat).trace-(1*centralCoeff C W⁻¹+B*biasCoeff C W⁻¹ e) at eqn
    rw [one_mul,← hU,gaussian_plane H hu f B] at eqn
    rw [eqn]
    exact directionalSupport hh hu f hb
  · obtain ⟨V,hv,heq⟩:=nominal_tangent hh f hb
    let A:=dualNormal C V.mat
    have Hpos : (C⁻¹-(2*(1:ℝ)) • A).PosDef := by rw [dualNormal_domain];exact positiveMatrix hv
    have hl := cumulant_support_lower a design_diag_pd Hpos zero_lt_one hb e hH
    have he' : tiltedCov C A 1=V.mat⁻¹ := by rw [tiltedCov,dualNormal_domain]
    change 1*(A*H.mat).trace-(1*centralCoeff C (tiltedCov C A 1)+B*biasCoeff C (tiltedCov C A 1) e)≤_ at hl
    simpa only [one_mul,he',A,e,gaussian_plane H hv f B,heq] using hl

theorem matrix_rate {η : Type*} [Fintype η] [DecidableEq η] (a : η) {H : M2} (hH : H.PosDef) (f : Bool) {B : ℝ}
    (hb : 0≤B) : rankRate η 1 C (registry (coord f)) B H=nominalCost H (coord f) B := by
  obtain ⟨X,hx,rfl⟩:=matrixCoversAll hH
  exact (nominal_gaussian a hx f hb).trans (nominalAgrees _ _ _)

private theorem free_le_at {η : Type*} [Fintype η] [DecidableEq η] (a : η) {H : M2} (hH : H.PosDef)
    (f : Bool) {B : ℝ} (hb : 0≤B) : freeRate η 1 C (registry (coord f)) H≤rankRate η 1 C (registry (coord f)) B H := by
  apply le_csInf (show {z : ℝ | orbitAccept η C 1 z H (spike B (registry (coord f)))}.Nonempty from admissible_factor a hH hb _)
  intro z hz
  exact csInf_le ⟨0,fun _ ⟨_,_,h⟩=>accepted_nonneg zero_lt_one design_diag_pd h⟩ ⟨B,hb,hz⟩

theorem competing_gaussian {η : Type*} [Fintype η] [DecidableEq η] (a : η) {H : Sym} (hH : H.Pos) (f : Bool) :
    freeRate η 1 C (registry (coord f)) H.mat=competing H f := by
  have hm := competingIsMinimum hH f
  have he : registry (coord f)≠0 := by intro h;have hi:=congrFun h (coord f);simp [registry] at hi
  refine le_antisymm ?_ ?_
  · obtain ⟨b,hb,hv⟩:=hm.1
    rw [←hv,←nominal_gaussian a hH f hb]
    exact free_le_at a (positiveMatrix hH) f hb
  · let b:=freeLength 1 C H.mat (registry (coord f))
    have hb : 0≤b := le_max_left ..
    have eqn := (free_affine_support a zero_lt_one design_diag_pd (positiveMatrix hH) he).1
    change freeRate η 1 C (registry (coord f)) H.mat = rankRate η 1 C (registry (coord f)) b H.mat at eqn
    rw [eqn,nominal_gaussian a hH f hb]
    exact hm.2 (mem_image_of_mem _ (show b∈Ici (0:ℝ) from hb))

theorem coord_ne (f : Bool) : coord f≠coord (!f) := by cases f <;> decide

theorem matrix_contact (f : Bool) :
    (contact f)^2=squaredContact 1 C (coord f) (coord (!f)) := by
  obtain ⟨_,_,he⟩:=Peak.Upper.overlap_upper f
  let V:=squaredContact 1 C (coord f) (coord (!f))
  have H:=paper_contact_geometry design_diag_pd zero_lt_one (coord f) (coord (!f)) (coord_ne f)
  have hcrit (b : ℝ) : b∈feasible f ↔ b∈Icc 0 V := by
    constructor
    · rintro ⟨hb,T,hT,hN,hJ⟩
      exact ⟨hb,(H.2.2.2 b hb).2.mp ⟨T.mat,positiveMatrix hT,(nominal_gaussian (0:Fin 2) hT f hb).trans_le hN,
        (competing_gaussian (0:Fin 2) hT (!f)).trans_le hJ⟩⟩
    · rintro ⟨hb,hh⟩
      obtain ⟨T,hT,hN,hJ⟩:=(H.2.2.2 b hb).2.mpr hh
      obtain ⟨T',hT',rfl⟩:=matrixCoversAll hT
      exact ⟨hb,T',hT',(nominal_gaussian (0:Fin 2) hT' f hb).symm.trans_le hN,
        (competing_gaussian (0:Fin 2) hT' (!f)).symm.trans_le hJ⟩
  rw [he,Set.ext hcrit,csSup_Icc H.1.le]

end
end ConfidenceBalls.Contact.Diagnostic
