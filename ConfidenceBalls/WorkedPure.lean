module

public import ConfidenceBalls.WorkedMixed
public import ConfidenceBalls.GaussianOrbitConcavity
public import ConfidenceBalls.GaussianLabelCandidate

/-! Known-label limits in the worked study design, including strict
increase above contact for both reliable pairs. -/

@[expose] public section

namespace ConfidenceBalls.Worked

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection MultiFace Contact
open scoped ENNReal Topology

noncomputable section

private theorem residual_nondiagonal (f : Bool) :
    Revealed.residualCov noise (Diagnostic.coord f) (some ()) none≠0 := by
  let i:=Diagnostic.coord f
  let Z:=GaussianMeanReduction.precision noise (Revealed.insertion i)
  let C:=Revealed.residualCov noise i
  have he : Z=noise⁻¹.submatrix (Revealed.retained i) (Revealed.retained i):=by
    unfold Z GaussianMeanReduction.precision Revealed.insertion
    rw [Matrix.transpose_transpose,pick_cov]
  have hz : Z (some ()) none≠0:=by
    rw [he]
    change (numbered Peak.G)⁻¹ (some (Diagnostic.coord f)) none≠0
    rw [numbered,Matrix.inv_submatrix_equiv,Peak.precision_eq]
    cases f <;> norm_num [Diagnostic.coord,Matrix.submatrix_apply,Peak.precision,Peak.sym3]
  have hi : Z*C=1:=Matrix.mul_nonsing_inv _ (Revealed.subspace_precision noise_pos i).det_pos.ne'.isUnit
  have h00 : 0<C none none:=(Revealed.residual_pos noise_pos i).diag_pos
  intro h
  change C (some ()) none=0 at h
  have hh:=congrArg (fun M : Full Unit=>M (some ()) none) hi
  change (Z*C) (some ()) none=(1:Full Unit) (some ()) none at hh
  simp only [Matrix.mul_apply,Fintype.sum_option,Fintype.sum_unique,h,mul_zero,add_zero,Matrix.one_apply_ne (by decide : (some () : Option Unit)≠none)] at hh
  exact mul_ne_zero hz h00.ne' hh

theorem reduced_nondiagonal (f : Bool) :
    Revealed.reduced noise (Diagnostic.coord f) (some ()) none≠0 := by
  rw [Revealed.reduced_eq noise_pos,Revealed.diagnosticScale,Matrix.mul_diagonal,Matrix.diagonal_mul]
  change ((Revealed.freeScale noise (Diagnostic.coord f))⁻¹*_)*1≠0
  rw [mul_one]
  exact mul_ne_zero (inv_ne_zero (Revealed.freeScale_pos noise_pos _).ne') (residual_nondiagonal f)

private theorem canonical_ratio :
    Tendsto (fun n : ℕ=>(n:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (div_self (Nat.cast_ne_zero.mpr hn.ne')).symm

theorem scalar_program (f : Bool) {B : ℝ} (hb : 0≤B) :
    Revealed.scalarProfile noise 1 (Diagnostic.coord f) B=oneProgram noise 1 B (Diagnostic.coord f) :=
  Revealed.finite_value id (fun n=>(n:ℝ)) zero_lt_one tendsto_natCast_atTop_atTop canonical_ratio noise_pos _ hb

theorem pure_strict (f : Bool) :
    StrictMonoOn (fun B=>oneProgram noise 1 B (Diagnostic.coord f)) (Ici (0:ℝ)) := by
  let i:=Diagnostic.coord f
  let t:=(Revealed.freeScale noise i)^2
  have ht : 0<t:=sq_pos_of_pos (Revealed.freeScale_pos noise_pos _)
  have hs:=scalar_strictMono (Revealed.reduced_positive noise_pos i) (Revealed.whitened noise_pos i) (reduced_nondiagonal f) zero_lt_one
  intro x hx y hy hxy
  change oneProgram noise 1 x _ < oneProgram noise 1 y _
  rw [← scalar_program f hx,← scalar_program f hy]
  exact hs (div_nonneg hx ht.le) (div_nonneg hy ht.le) ((div_lt_div_iff_of_pos_right ht).mpr hxy)

theorem pure_continuous (f : Bool) :
    ContinuousOn (fun B=>oneProgram noise 1 B (Diagnostic.coord f)) (Ici (0:ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply SeqContinuous.continuous
  intro b B hb
  have hh:=Contact.scalar_finite id (fun n=>(n:ℝ)) (fun n=>(b n:ℝ)) zero_lt_one tendsto_natCast_atTop_atTop canonical_ratio
    noise_pos (Diagnostic.coord f) (fun n=>(b n).2) (continuous_subtype_val.continuousAt.tendsto.comp hb)
  change Tendsto (fun n=>oneProgram noise 1 (b n : ℝ) _) atTop (𝓝 (oneProgram noise 1 (B:ℝ) _))
  simpa only [scalar_program f (b _).2] using hh

theorem pure_cap (f : Bool) (B : ℝ) :
    oneProgram noise 1 B (Diagnostic.coord f)≤(if f then 0.539 else 0.751) := by
  apply csSup_le (insert_nonempty _ _)
  rintro z (rfl|⟨S,hS,_,he⟩)
  · cases f <;> norm_num
  · let T:=unnumbered S
    have hh : numbered T=S:=numbered_surj _
    have ht:=(numbered_face f T).mp (hh.symm ▸ hS)
    have hpos:=Peak.Upper.closedFacePositive ht
    have hval:=Peak.Upper.pure_cap ht
    rw [← he,← hh,numbered_diag,numbered_point hpos.isHermitian.isSymm]
    exact hval.le

theorem pure_escape (f : Bool) {b : ℕ→ℝ} (hb : ∀n,0≤b n) (h : Tendsto b atTop atTop) :
    Tendsto (fun n=>oneProgram noise 1 (b n) (Diagnostic.coord f)) atTop
      (𝓝 (Radial.upperRadius 1 0 1*Gram.value (design study (freeFace (Diagnostic.coord f))))) := by
  have hf:=Revealed.scalar_revealed_limit noise_pos (Diagnostic.coord f) zero_lt_one b h
  simp only [scalar_program f (hb _)] at hf
  have eq:=Revealed.pair_gls study_pos (Diagnostic.coord f) 1
  rw [original_covariance] at eq
  rwa [←eq]

end
end ConfidenceBalls.Worked
