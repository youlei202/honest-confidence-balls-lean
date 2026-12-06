module

public import ConfidenceBalls.WorkedPure
public import ConfidenceBalls.GaussianRegistryTheorem
public import ConfidenceBalls.ContactPlateauWorked

/-! Identification of the worked fixed-bias curve with the minimax
width on the original three studies. All radii are squared and in units
of the confidence exponent divided by the precision. -/

@[expose] public section

namespace ConfidenceBalls.Worked

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def mixed (f : Bool) (c : ℝ):=Peak.Upper.shellValue f (c^2)
def pure (f : Bool) (c : ℝ):=oneProgram noise 1 (c^2) (Diagnostic.coord f)
def curve (f : Bool) (c : ℝ):=if c<Diagnostic.contact f then mixed f c else pure f c
def common (c : ℝ):=max (curve true c) (curve false c)
def maximizers (F : ℝ→ℝ):={c | 0≤c ∧ F c=Peak.Upper.freePeak}

theorem contact_pos (f : Bool) : 0<Diagnostic.contact f:=by
  obtain ⟨hl,hu⟩:=Peak.Upper.center_before_contact f
  exact hl.trans_lt hu

theorem threshold_eq (f : Bool) : threshold study 1 (Diagnostic.coord f) (Diagnostic.coord (!f))=(Diagnostic.contact f)^2:=by
  rw [threshold,original_covariance,show MultiFace.diag noise=Peak.C from numbered_diag _]
  exact (Diagnostic.matrix_contact f).symm

theorem pure_below (f : Bool) (c : ℝ) : pure f c≤0.751:=by
  have hh:=pure_cap f (c^2)
  cases f <;> dsimp only [pure] <;> norm_num at hh ⊢ <;> linarith only [hh]

theorem mixed_above (f : Bool) {c : ℝ} (hc : 0≤c) (ht : c≤Diagnostic.contact f) :
    0.98<mixed f c := by
  rcases ht.lt_or_eq with ht|rfl
  · have hh:=Peak.Upper.shell_above_line f (sq_nonneg c) ((sq_lt_sq₀ hc (contact_pos f).le).mpr ht)
    have h0 : 0≤(1.28-0.98)*c^2/(Diagnostic.contact f)^2:=by positivity
    change 0.98<Peak.Upper.shellValue f (c^2)
    linarith only [hh,h0]
  · exact lt_of_lt_of_le (by norm_num) (Peak.Upper.at_contact_height f)

theorem closed_eq_mixed (f : Bool) {c : ℝ} (hc : 0≤c) (ht : c≤Diagnostic.contact f) :
    closedCurve noise 1 (c^2) (Diagnostic.coord f) (Diagnostic.coord (!f))=mixed f c := by
  rw [closedCurve,mixed_value f (sq_nonneg c)]
  apply max_eq_right
  exact (pure_below f c).trans ((by norm_num : (0.751:ℝ)≤0.98).trans (mixed_above f hc ht).le)

theorem fixed_regime (d : ℕ→ℕ) (L : ℕ→ℝ) (hd : ∃D : ℝ,∀ᶠ n in atTop, |(d n:ℝ)-L n|≤D)
    (f : Bool) {c : ℝ} (hc : 0≤c) : registryRegime study d L (fun _=>c^2) 1 (Diagnostic.coord f) (Diagnostic.coord (!f)) (curve f c) := by
  rw [registryRegime,threshold_eq,original_covariance]
  rcases lt_trichotomy c (Diagnostic.contact f) with lo|rfl|hi
  · have hb:=(sq_lt_sq₀ hc (contact_pos f).le).mpr lo
    refine Or.inl ⟨c^2,tendsto_const_nhds,hb.ne,?_⟩
    rw [ite_eq_left hb,closed_eq_mixed f hc lo.le,curve,ite_eq_left lo]
  · obtain ⟨D,hD⟩:=hd
    refine Or.inr (Or.inl ⟨⟨D,?_⟩,?_⟩)
    · simpa only [one_mul,sub_self,abs_zero,mul_zero,add_zero] using hD
    · simp [curve,pure]
  · have hb:=(sq_lt_sq₀ (contact_pos f).le hc).mpr hi
    refine Or.inl ⟨c^2,tendsto_const_nhds,hb.ne',?_⟩
    rw [ite_eq_right hb.not_gt,curve,ite_eq_right hi.not_gt,pure]

theorem fixed_limit (d : ℕ→ℕ) (N L : ℕ→ℝ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 1)) (hN : ∀n,0<N n)
    (hd : ∃D : ℝ,∀ᶠ n in atTop, |(d n:ℝ)-L n|≤D) (f : Bool) {c : ℝ} (hc : 0≤c) :
    Tendsto (fun n=>rawSquared (d n) (N n) (L n) study (Diagnostic.coord f) (Diagnostic.coord (!f)) (c^2)) atTop (𝓝 (curve f c)) :=
  registry_squared_limit d N L _ zero_lt_one hL hv hN study_pos _ _ (Diagnostic.coord_ne f) (fun _=>sq_nonneg _) (fixed_regime d L hd f hc)

theorem curve_below_peak (f : Bool) {c : ℝ} (_ : 0≤c) : curve f c≤Peak.Upper.freePeak := by
  have hh:=Peak.Upper.peak_lower
  change 2153172433/(10:ℝ)^9<Peak.Upper.freePeak at hh
  by_cases h : c<Diagnostic.contact f
  · rw [curve,ite_eq_left h];exact Peak.Upper.shell_le_peak f _
  · rw [curve,ite_eq_right h]
    exact (pure_below f c).trans ((by norm_num : (0.751:ℝ)≤2153172433/10^9).trans hh.le)

theorem pure_strict_length (f : Bool) : StrictMonoOn (pure f) (Ici (0:ℝ)) := by
  intro x hx y hy hxy
  exact pure_strict f (sq_nonneg x) (sq_nonneg y) ((sq_lt_sq₀ hx hy).mpr hxy)

theorem pure_continuous_length (f : Bool) : Continuous (pure f) := by
  exact (pure_continuous f).comp_continuous (continuous_pow 2) (fun c=>sq_nonneg c)

theorem mixed_continuous (f : Bool) : ContinuousOn (mixed f) (Icc 0 (Diagnostic.contact f)) :=
  (Peak.Upper.shell_continuous f).comp (continuous_pow 2).continuousOn
    (fun c h=>⟨sq_nonneg c,(sq_le_sq₀ h.1 (contact_pos f).le).mpr h.2⟩)

theorem pure_limit (f : Bool) {c : ℕ→ℝ} (h : Tendsto c atTop atTop) :
    Tendsto (fun n=>pure f (c n)) atTop
      (𝓝 (Radial.upperRadius 1 0 1*Gram.value (design study (freeFace (Diagnostic.coord f))))) :=
  pure_escape f (fun n=>sq_nonneg _) ((tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide)).comp h)

end
end ConfidenceBalls.Worked
