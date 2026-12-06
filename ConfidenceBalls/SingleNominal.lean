module

public import ConfidenceBalls.GaussianIsotropic
public import ConfidenceBalls.GaussianPowerLimit
public import ConfidenceBalls.SingleLowerNorm

/-! A diagnostic test whose probability is exponentially small at every
point of an exact bias sphere also has vanishing probability under the
common Gaussian diagnostic law at a strict interior witness. -/

@[expose] public section

namespace ConfidenceBalls.SingleLower

open MeasureTheory ProbabilityTheory Real Filter Set GaussianIsotropic GaussianPower
open scoped ENNReal NNReal Topology

noncomputable section

theorem affine_diagnostic {d : ℕ} (b : Vec d) :
    (normalScale √2).map (fun z => b+z) = affine b √2 := by
  rw [normalScale,affine,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem unit_mono {v s a x y : ℝ} (hs : 0 < s) (hh : 0 < 1-s*(v-1)) (h : x ≤ y) :
    unitBound v s a x ≤ unitBound v s a y := by
  unfold unitBound
  gcongr

private theorem direction (a b : ℝ) {d : ℕ} {L : ℝ} (hL : 0 < L)
    (hb : 0 ≤ b) (x : Vec d) (hx : 0 < ‖x‖) :
    ∃ m : Vec d, ‖m‖^2/L = b ∧
      (‖a • x-m‖^2/(√2)^2)/L = (a*(‖x‖/√L)-√b)^2/2 := by
  let m := (√b*√L/‖x‖) • x
  have hm : ‖m‖ = √b*√L := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ hx.ne']
  have hd : ‖a • x-m‖ = |a*‖x‖-√b*√L| := by
    dsimp [m]
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    calc
      _ = |(a-√b*√L/‖x‖)*‖x‖| := by rw [abs_mul,abs_of_nonneg (norm_nonneg x)]
      _ = _ := by rw [sub_mul,div_mul_cancel₀ _ hx.ne']
  refine ⟨m,?_,?_⟩
  · rw [hm,mul_pow,sq_sqrt hb,sq_sqrt hL.le,mul_div_cancel_right₀ _ hL.ne']
  · have he : a*(‖x‖/√L)-√b = (a*‖x‖-√b*√L)/√L := by field_simp
    rw [hd,sq_abs,he,div_pow,sq_sqrt hL.le,sq_sqrt (by norm_num : (0:ℝ)≤2)]
    ring

private theorem test_on_direction {d : ℕ} {v : ℝ≥0} (hv : 0 < v) {s u z L a b : ℝ}
    (hL : 0 < L) (hb : 0 ≤ b) (hs : 0 < s) (hh : 0 < 1-s*((v:ℝ)-1))
    (x : Vec d) (hx : 0 < ‖x‖) (f : Vec d → ℝ≥0∞) (hf : Measurable f) (hf1 : ∀ x, f x ≤ 1)
    (hp : ∀ m : Vec d, ‖m‖^2/L=b → ∫⁻ y, f y ∂affine m √2 ≤ ENNReal.ofReal (3*exp (-L)))
    (hu : unitBound v s (d/L) ((a*(‖x‖/√L)-√b)^2/2) ≤ u) :
    ∫⁻ y, f y ∂affine (a • x) (√2*√v) ≤ ENNReal.ofReal (3*exp (-(1-z)*L)) +
      ENNReal.ofReal (exp (-(s*(z-u))*L)) := by
  obtain ⟨m,hm,hd⟩ := direction a b hL hb x hx
  have h := GaussianIsotropic.transfer m (a • x) (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) hv hs hh (z*L) f hf hf1
  apply h.trans
  apply add_le_add
  · calc
      _ ≤ ENNReal.ofReal (exp (z*L))*ENNReal.ofReal (3*exp (-L)) :=
        mul_le_mul_right (hp m hm) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le,mul_left_comm,← exp_add]
        congr 3
        ring
  · apply threshold_bound hs hL (Nat.cast_nonneg _) hh
    rwa [hd]

private theorem open_tolerance {v c s τ B u : ℝ} (hτ : 0 < τ)
    (hu : unitBound v s τ ((c*√τ-√B)^2/2)<u) :
    ∃ e > 0, e < √τ ∧ unitBound v s τ ((|c*√τ-√B|+|c| * e)^2/2)<u := by
  have ht : ContinuousAt (fun e : ℝ => unitBound v s τ ((|c*√τ-√B|+|c| * e)^2/2)) 0 := by
    unfold unitBound
    fun_prop
  have h0 := ht.tendsto.eventually_lt_const (show _ < u by simp [hu])
  have he := h0.and (eventually_lt_nhds (sqrt_pos.mpr hτ))
  obtain ⟨e,⟨he,he'⟩,hp⟩ := ((eventually_nhdsWithin_of_eventually_nhds he).and
    (self_mem_nhdsWithin : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioi 0)).exists
  exact ⟨e,hp,he',he⟩

private theorem typical_point {d : ℕ} {L τ e : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (he : 0 < e) (he' : e < √τ) (x : Vec d)
    (hlo : (√τ-e)^2*L < ‖x‖^2) (hhi : ‖x‖^2 < (√τ+e)^2*L) :
    0 < ‖x‖ ∧ |‖x‖/√L-√τ| ≤ e := by
  have hsq := sq_sqrt hL.le
  have hp := sqrt_pos.mpr hL
  have ht := sqrt_pos.mpr hτ
  have hleft : (√τ-e)*√L < ‖x‖ := by
    have := (sq_lt_sq₀ (mul_nonneg (sub_pos.mpr he').le hp.le) (norm_nonneg x)).mp
    apply this
    rwa [mul_pow,hsq]
  have hright : ‖x‖ < (√τ+e)*√L := by
    apply (sq_lt_sq₀ (norm_nonneg x) (by positivity : 0 ≤ (√τ+e)*√L)).mp
    rwa [mul_pow,hsq]
  exact ⟨(mul_pos (sub_pos.mpr he') hp).trans hleft,abs_le.mpr
    ⟨by linarith [(lt_div_iff₀ hp).mpr hleft],by linarith [(div_lt_iff₀ hp).mpr hright]⟩⟩

private theorem shift_le {c R a B b e : ℝ} (hR : |R-a| ≤ e) :
    (c*R-√b)^2/2 ≤ (|c*a-√B|+|c| * e+|√B-√b|)^2/2 := by
  have he : c*R-√b = c*a-√B+c*(R-a)+(√B-√b) := by ring
  have h : |c*R-√b| ≤ |c*a-√B| + |c| * e + |√B-√b| := by
    calc
      _ = |c*a-√B+c*(R-a)+(√B-√b)| := congrArg abs he
      _ ≤ |c*a-√B+c*(R-a)| + |√B-√b| := abs_add_le _ _
      _ ≤ (|c*a-√B| + |c*(R-a)|) + |√B-√b| := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; gcongr
  have hpos := (abs_nonneg (c*R-√b)).trans h
  have hs := (sq_le_sq₀ (abs_nonneg (c*R-√b)) hpos).mpr h
  rw [sq_abs] at hs
  linarith

private theorem integral_cut {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    (g : α → ℝ≥0∞) (hg : ∀ x, g x ≤ 1) (lo hi : Set α) (hlo : MeasurableSet lo)
    (hhi : MeasurableSet hi) {A : ℝ≥0∞} (hgood : ∀ x, x ∉ lo → x ∉ hi → g x ≤ A) :
    ∫⁻ x, g x ∂P ≤ P lo + P hi + A := by
  rw [← lintegral_add_compl _ (hlo.union hhi)]
  apply add_le_add
  · calc
      _ ≤ ∫⁻ _ in lo ∪ hi, 1 ∂P := setLIntegral_mono measurable_const fun x _ => hg x
      _ ≤ _ := by simp [measure_union_le]
  · calc
      _ ≤ ∫⁻ _ in (lo ∪ hi)ᶜ, A ∂P := setLIntegral_mono measurable_const fun x hx =>
        hgood x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))
      _ ≤ _ := by rw [setLIntegral_const]; exact mul_le_of_le_one_right' prob_le_one

theorem nominal_small_test (k : ℕ → ℕ) (L Bn : ℕ → ℝ) {τ B t : ℝ}
    (hτ : 0 < τ) (hB : 0 ≤ B) (ht : 0 < t) (hcost : Radial.rate τ (B/2) (t/2)<1)
    (hL : Tendsto L atTop atTop) (hk : Tendsto (fun n => (k n:ℝ)/L n) atTop (𝓝 τ))
    (hBn : Tendsto Bn atTop (𝓝 B)) (hnB : ∀ᶠ n in atTop, 0 ≤ Bn n)
    (f : (n : ℕ) → Vec (k n) → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) (hf1 : ∀ n x, f n x ≤ 1)
    (hsmall : ∀ᶠ n in atTop, ∀ b : Vec (k n), ‖b‖^2/L n=Bn n →
      ∫⁻ x, f n x ∂affine b √2 ≤ ENNReal.ofReal (3*exp (-L n))) :
    Tendsto (fun n => ∫⁻ x, f n x ∂normalScale √(t/τ)) atTop (𝓝 0) := by
  have hb' : 0 ≤ B/2 := by positivity
  obtain ⟨v,hv,hr⟩ := Radial.exists_radial_param hτ hb' (show 0<t/2 by positivity)
  have he := Radial.rate_at_root hτ hb' hv
  rw [hr] at he
  let c := v * √(B/τ)
  have hc : c*√τ=v*√B := by
    dsimp [c]
    rw [sqrt_div hB]
    field_simp
  have hvar : c^2+(√2*√v)^2=(√(t/τ))^2 := by
    dsimp [c]
    rw [mul_pow,mul_pow,sq_sqrt (div_nonneg hB hτ.le),sq_sqrt hv.le,
      sq_sqrt (by norm_num : (0:ℝ)≤2),sq_sqrt (div_nonneg ht.le hτ.le)]
    dsimp [Radial.radiusAt] at hr
    field_simp
    linarith
  let b₀ := (c*√τ-√B)^2/2
  let j := τ*(v-1-log v)/2+b₀/2
  have hj : j < 1 := by
    have hj' : j = Radial.energy τ (B/2) v/2 := by
      dsimp [j,b₀]
      rw [hc,show v*√B-√B=(v-1)*√B by ring,mul_pow,sq_sqrt hB]
      unfold Radial.energy
      ring
    rwa [hj',← he]
  obtain ⟨z,hjz,hz⟩ := exists_between hj
  obtain ⟨u,hju,hu⟩ := exists_between hjz
  obtain ⟨s,hs,hh,hub⟩ := choose_power hju
  obtain ⟨e,he0,he',heu⟩ := open_tolerance hτ (by exact hub : unitBound v s τ b₀<u)
  have hnear : ∀ᶠ n in atTop, unitBound v s ((k n:ℝ)/L n)
      ((|c*√τ-√B| + |c| * e + |√B-√(Bn n)|)^2/2)<u := by
    have hbnd : Tendsto (fun n => (|c*√τ-√B| + |c| * e + |√B-√(Bn n)|)^2/2)
        atTop (𝓝 ((|c*√τ-√B| + |c| * e)^2/2)) := by
      simpa using (((tendsto_const_nhds (x := |c*√τ-√B| + |c| * e)).add
        (((tendsto_const_nhds (x := √B)).sub hBn.sqrt).abs)).pow 2).div_const 2
    have hu' := (unitBound_continuous hh.ne' τ ((|c*√τ-√B| + |c| * e)^2/2)).tendsto.comp
      ((tendsto_const_nhds (x := s)).prodMk_nhds (hk.prodMk_nhds hbnd))
    exact hu'.eventually_lt_const heu
  let w₁ := (√τ-e)^2
  let w₂ := (√τ+e)^2
  have h₁ : w₁<τ := by dsimp [w₁]; nlinarith [sq_sqrt hτ.le,mul_pos he0 (sub_pos.mpr he')]
  have h₂ : τ<w₂ := by dsimp [w₂]; nlinarith [sq_sqrt hτ.le,mul_pos he0 (sqrt_pos.mpr hτ)]
  have hlo := norm_lower_concentration k L hτ hτ h₁ hL hk
  have hhi := norm_upper_concentration k L hτ hτ h₂ hL hk
  have hstd (d : ℕ) : normalScale (E := Vec d) √(τ/τ) = stdGaussian (Vec d) := by
    simp [hτ.ne',normalScale]
  simp only [hstd] at hlo hhi
  have herr := test_error_vanish (C := 3) hL hz hu hs
  have hall := (hlo.add hhi).add herr
  simp only [zero_add] at hall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hall
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hsmall,hnear,hnB,hL.eventually_gt_atTop 0] with n hn hnear' hbn hLn
  let P := stdGaussian (Vec (k n))
  let G := fun x : Vec (k n) => ∫⁻ y, f n y ∂affine (c • x) (√2*√v)
  have hG (x : Vec (k n)) : G x ≤ 1 := (lintegral_mono (hf1 n)).trans (by simp)
  have hsum := GaussianIsotropic.sum_standard (d := k n) c (√2*√v) √(t/τ) hvar
  have hmix : (∫⁻ x, f n x ∂normalScale √(t/τ)) = ∫⁻ x, G x ∂P := by
    rw [normalScale,← hsum,lintegral_map (hf n) (by fun_prop),
      lintegral_prod _ (show AEMeasurable (fun p : Vec (k n) × Vec (k n) =>
        f n (c • p.1 + (√2*√v) • p.2)) (P.prod P) from ((hf n).comp (by fun_prop)).aemeasurable)]
    apply lintegral_congr
    intro x
    dsimp [G,affine]
    rw [lintegral_map (hf n) (by fun_prop)]
  rw [hmix]
  apply integral_cut P G hG _ _
    (measurableSet_le (by fun_prop) measurable_const) (measurableSet_le measurable_const (by fun_prop))
  intro x hxl hxh
  have htyp := typical_point hLn hτ he0 he' x (lt_of_not_ge hxl) (lt_of_not_ge hxh)
  apply test_on_direction (v := ⟨v,hv.le⟩) (by exact hv) hLn hbn hs hh x htyp.1 _ (hf n)
    (hf1 n) hn
  exact ((unit_mono hs hh (shift_le htyp.2)).trans hnear'.le)

end
end ConfidenceBalls.SingleLower
