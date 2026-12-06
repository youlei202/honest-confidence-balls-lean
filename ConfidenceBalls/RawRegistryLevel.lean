module

public import ConfidenceBalls.RawRegistryExperiment

/-! Changing the reference confidence exponent rescales physical bias.
The nested profile is uniformly stable under this change, including at a
flat maximum and at the label identification point. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def boundedLevel (L l : ℕ→ℝ) : Prop:=∃C : ℝ,∀ᶠ n in atTop,|l n-L n|≤C

theorem level_limits {L l : ℕ→ℝ} (hL : Tendsto L atTop atTop) (hr : Tendsto (fun n=>l n/L n) atTop (𝓝 1)) :
    Tendsto l atTop atTop ∧ Tendsto (fun n=>L n/l n) atTop (𝓝 1) := by
  refine ⟨?_,by simpa only [inv_div,inv_one] using hr.inv₀ one_ne_zero⟩
  apply (hr.pos_mul_atTop one_pos hL).congr'
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ hn.ne'

theorem scaled_shell (d : ℕ) {N L l : ℝ} (hN : 0<N) (hL : 0<L) (hl : 0<l) (i : Fin 2) (b : ℝ) :
    rawShell d N L i b=rawShell d N l i (L/l*b) := by
  ext s
  rw [raw_shell_iff _ hN hL,raw_shell_iff _ hN hl]
  field_simp

theorem scaled_prefix (d : ℕ) {N L l : ℝ} (hN : 0<N) (hL : 0<L) (hl : 0<l) (i : Fin 2) (B : ℝ) :
    rawPrefix d N L i B=rawPrefix d N l i (L/l*B) := by
  have ha : 0<L/l:=div_pos hL hl
  ext t
  constructor
  · rintro ⟨b,hb,hs⟩
    exact ⟨L/l*b,⟨mul_nonneg ha.le hb.1,mul_le_mul_of_nonneg_left hb.2 ha.le⟩,scaled_shell d hN hL hl i b ▸ hs⟩
  · rintro ⟨b,hb,hs⟩
    let x:=b/(L/l)
    have hx : x≤B:=(div_le_iff₀ ha).mpr ((mul_comm (L/l) B) ▸ hb.2)
    refine ⟨x,⟨div_nonneg hb.1 ha.le,hx⟩,?_⟩
    rw [scaled_shell d hN hL hl i x,show L/l*x=b by dsimp only [x];field_simp]
    exact hs

theorem envelope_dilate {G : Full (Fin 2)} (hG : G.PosDef) {τ B a : ℝ} (hτ : 0<τ) (hB : 0≤B)
    (ha : 0<a) (i j : Fin 2) : envelope G τ (a*B) i j≤max 1 a*envelope G τ B i j := by
  by_cases ha' : a≤1
  · rw [max_eq_left ha',one_mul]
    exact envelope_mono hG hτ (mul_nonneg ha.le hB) (mul_le_of_le_one_left hB ha') i j
  have hai : a⁻¹≤1:=inv_le_one_of_one_le₀ (le_of_not_ge ha')
  rw [max_eq_right (le_of_not_ge ha')]
  apply csSup_le
  · exact ⟨_,0,⟨le_rfl,mul_nonneg ha.le hB⟩,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hu:=label_radial_scale (η:=FactorIndex) hG (twoFaces i j) (freeFace i) hτ (inv_pos.mpr ha) hai (spike x (registry i))
    have he : a⁻¹•spike x (registry i)=spike (a⁻¹*x) (registry i):=by simp only [spike,smul_smul]
    have hpos : 0≤a⁻¹*x:=mul_nonneg (inv_nonneg.mpr ha.le) hx.1
    rw [he,two_value_formula (0:FactorIndex) hG hτ hpos i j,two_value_formula (0:FactorIndex) hG hτ hx.1 i j] at hu
    have hb' : a⁻¹*x≤B:=(mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr ha.le)).trans_eq (inv_mul_cancel_left₀ ha.ne' _)
    have hh:=mul_le_mul_of_nonneg_left (hu.trans (point_le_envelope hG hτ hpos hb' i j)) ha.le
    rwa [mul_inv_cancel_left₀ ha.ne'] at hh

theorem envelope_cap {G : Full (Fin 2)} (hG : G.PosDef) {τ B : ℝ} (hτ : 0<τ) (hB : 0≤B) (i j : Fin 2) :
    0≤envelope G τ B i j ∧ envelope G τ B i j≤configurationBound G τ := by
  refine ⟨(closed_nonneg hG hτ le_rfl i j).trans (point_le_envelope hG hτ le_rfl hB i j),?_⟩
  apply csSup_le
  · exact ⟨_,0,⟨le_rfl,hB⟩,rfl⟩
  · rintro _ ⟨b,hb,rfl⟩;exact closed_bounded hG hτ hb.1 i j

theorem layer_change (d : ℕ→ℕ) (L l b : ℕ→ℝ) {τ T : ℝ} (hL : Tendsto L atTop atTop)
    (hl : Tendsto l atTop atTop) (hbound : boundedLevel L l) (hc : contactLayer d L b τ T) :
    contactLayer d l (fun n=>max (L n/l n) 0*b n) τ T := by
  obtain ⟨D,hD⟩:=hc
  obtain ⟨C,hC⟩:=hbound
  refine ⟨D+(|τ|+|T|)*C,?_⟩
  filter_upwards [hD,hC,hL.eventually_gt_atTop 0,hl.eventually_gt_atTop 0] with n hn he hpos hj
  rw [max_eq_left (div_nonneg hpos.le hj.le)]
  have h₀ : |(d n:ℝ)-τ*l n|≤|(d n:ℝ)-τ*L n|+|τ| *C:=by
    rw [show (d n:ℝ)-τ*l n=((d n:ℝ)-τ*L n)+(-(l n-L n))*τ by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_neg,mul_comm |l n-L n|];gcongr
  have h₁ : l n*|L n/l n*b n-T|≤L n*|b n-T|+|T| *C:=by
    rw [← abs_of_pos hj,← abs_mul,← abs_of_pos hpos,← abs_mul]
    have heq : l n*(L n/l n*b n-T)=L n*(b n-T)+(-(l n-L n))*T:=by field_simp;ring
    rw [abs_of_pos hpos,abs_of_pos hj,heq]
    apply (abs_add_le ..).trans
    rw [abs_mul (-(l n-L n)) T,abs_neg,mul_comm |l n-L n|];gcongr
  linarith

end
end ConfidenceBalls.Raw.Registry
