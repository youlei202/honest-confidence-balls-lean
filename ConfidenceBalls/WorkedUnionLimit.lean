module

public import ConfidenceBalls.WorkedCommon

/-! The maximum of the two curves is the actual minimax width when
precision is required under either label on the same pair of shells. -/

@[expose] public section

namespace ConfidenceBalls.Worked

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def unionRadius (d : ℕ) (N L c : ℝ):=
  Experiment.radius (original (N⁻¹•study)) Prod.fst (coverage (twoFaces (Diagnostic.coord false) (Diagnostic.coord true)))
    (rawShell d N L (Diagnostic.coord false) (c^2)∪rawShell d N L (Diagnostic.coord true) (c^2)) (SingleLower.ee (-L))

def unionSquared (d : ℕ) (N L c : ℝ):=N*(unionRadius d N L c).toReal^2/L

private theorem fixed_nonneg (f : Bool) (c : ℝ) : 0≤curve f c := by
  by_cases hc : c<Diagnostic.contact f
  · rw [curve,ite_eq_left hc]
    by_cases hn : (Peak.Upper.mixedValues (fun H=>Peak.nominalCost H (Diagnostic.coord f) (c^2)≤1)).Nonempty
    · obtain ⟨z,hz⟩:=hn
      have hh : 0≤z:=by
        obtain ⟨S,V,a,hs,hv,hd,_,ha,rfl⟩:=hz
        exact Peak.Upper.pair_nonneg hs hv hd ha
      exact hh.trans (le_csSup (Peak.Upper.mixed_bounded _) hz)
    · rw [mixed,Peak.Upper.shellValue,not_nonempty_iff_eq_empty.mp hn,Real.sSup_empty]
  · rw [curve,ite_eq_right hc,pure,oneProgram]
    apply le_csSup _ (mem_insert _ _)
    refine ⟨0.751,?_⟩
    rintro z (rfl|⟨S,hs,_,h⟩)
    · norm_num
    · let V:=unnumbered S
      have hV : numbered V=S:=numbered_surj _
      have hv:=(numbered_face f V).mp (hV.symm ▸ hs)
      rw [←h,←hV,numbered_diag,numbered_point (Peak.Upper.closedFacePositive hv).isHermitian.isSymm]
      exact (Peak.Upper.pure_cap hv).le.trans (by cases f <;> norm_num)

private theorem faces (f : Bool) :
    twoFaces (Diagnostic.coord f) (Diagnostic.coord (!f))=twoFaces (Diagnostic.coord false) (Diagnostic.coord true) := by
  cases f
  · rfl
  · exact Finset.pair_comm ..

theorem union_normalized_limit (d : ℕ→ℕ) (N L : ℕ→ℝ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 1)) (hN : ∀n,0<N n)
    (hd : ∃D : ℝ,∀ᶠ n in atTop, |(d n:ℝ)-L n|≤D) {c : ℝ} (hc : 0≤c) :
    Tendsto (fun n=>unionSquared (d n) (N n) (L n) c) atTop (𝓝 (common c)) := by
  let R n:=unionRadius (d n) (N n) (L n) c
  obtain ⟨K,hK,hcov,hwidth⟩:=registry_original_ball d N L zero_lt_one hL hv hN study_pos _ _ (Diagnostic.coord_ne false)
  have he (f : Bool) : LabelSelection.selected f (Diagnostic.coord false) (Diagnostic.coord true)=Diagnostic.coord f:=by cases f <;> rfl
  have hw (ε : ℝ) (hε : 0<ε) (f : Bool) :
      ∀ᶠ n in atTop,Experiment.valid (original ((N n)⁻¹•study)) Prod.fst (K n)
        (rawShell (d n) (N n) (L n) (Diagnostic.coord f) (c^2)) (ENNReal.ofReal (√(L n*(curve f c+ε)/N n))) (SingleLower.ee (-L n)):=by
    specialize hwidth f (fun _=>c^2) (fun _=>sq_nonneg c) (curve f c)
    simp only [Bool.not_false,he] at hwidth
    exact hwidth (fixed_regime d L hd f hc) ε hε
  have hu (ε : ℝ) (hε : 0<ε) : ∀ᶠ n in atTop,R n≤ENNReal.ofReal (√(L n*(common c+ε)/N n)) := by
    filter_upwards [hw ε hε false,hw ε hε true,hL.eventually_gt_atTop 0] with n h₁ h₂ hl
    have lecap (f : Bool) : ENNReal.ofReal (√(L n*(curve f c+ε)/N n))≤ENNReal.ofReal (√(L n*(common c+ε)/N n)) := by
      have h : curve f c≤common c:=by cases f;exact le_max_right ..;exact le_max_left ..
      exact ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h (le_refl ε)) hl.le) (hN n).le))
    apply sInf_le
    refine ⟨K n,hK n,hcov n,?_⟩
    rintro x (h|h)
    · exact Experiment.valid_mono h₁ Subset.rfl (lecap false) x h
    · exact Experiment.valid_mono h₂ Subset.rfl (lecap true) x h
  have hf : ∀ᶠ n in atTop,R n≠⊤:=(hu 1 zero_lt_one).mono fun _ h=>ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have lb (f : Bool) : ∀ᶠ n in atTop,rawSquared (d n) (N n) (L n) study (Diagnostic.coord f) (Diagnostic.coord (!f)) (c^2)≤unionSquared (d n) (N n) (L n) c:=by
    filter_upwards [hf,hL.eventually_gt_atTop 0] with n hn hl
    rw [rawSquared,faces,unionSquared]
    have hsub : rawShell (d n) (N n) (L n) (Diagnostic.coord f) (c^2)⊆
        rawShell (d n) (N n) (L n) (Diagnostic.coord false) (c^2)∪rawShell (d n) (N n) (L n) (Diagnostic.coord true) (c^2):=by
      cases f;exact subset_union_left;exact subset_union_right
    have hr:=Experiment.radius_mono (P:=original ((N n)⁻¹•study)) (target:=Prod.fst) (A:=coverage (twoFaces (Diagnostic.coord false) (Diagnostic.coord true))) Subset.rfl hsub (SingleLower.ee (-L n))
    have ht:=ENNReal.toReal_mono hn hr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg ht 2) (hN n).le) hl.le
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have h := (fixed_limit d N L hL hv hN hd true hc).max (fixed_limit d N L hL hv hN hd false hc)
    filter_upwards [h.eventually (lt_mem_nhds ha),lb true,lb false] with n hn ht hf'
    exact hn.trans_le (max_le ht hf')
  · intro b hb
    let ε:=(b-common c)/2
    have heps : 0<ε:=half_pos (sub_pos.mpr hb)
    have h0 : 0≤common c:=(fixed_nonneg true c).trans (le_max_left ..)
    filter_upwards [hu ε heps,hL.eventually_gt_atTop 0] with n hn hl
    have hR:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hR
    have hs:=pow_le_pow_left₀ ENNReal.toReal_nonneg hR 2
    rw [sq_sqrt (div_nonneg (mul_nonneg hl.le (add_nonneg h0 heps.le)) (hN n).le)] at hs
    change N n*(R n).toReal^2/L n<b
    calc
      _≤N n*(L n*(common c+ε)/N n)/L n:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (hN n).le) hl.le
      _=common c+ε:=by field_simp [hl.ne',(hN n).ne']
      _<b:=by dsimp only [ε];linarith

end
end ConfidenceBalls.Worked
