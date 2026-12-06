module

public import ConfidenceBalls.RawUnknownShape

/-! Uniform Gaussian comparisons for actual iid rows with an unknown
repeated study block. The ordinary and contact conclusions use the
sample-size powers in the paper. All pilot rules and errors precede
the quantifiers over means, laws and admissible covariance families. -/

@[expose] public section

namespace ConfidenceBalls.Raw

open Filter MeasureTheory ProbabilityTheory Real Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

noncomputable section

private theorem weak_parameters {l : ℕ→ℝ} {n : ℕ→ℕ} {β C lo : ℝ} (hb : 0<β) (hC : 0≤C) (hlo : 0<lo)
    (hL : Tendsto l atTop atTop) (hn : ∀ᶠ i in atTop,0<n i) (hx : Tendsto (fun i => l i/(n i:ℝ)) atTop (𝓝 0)) :
    let T i := weakShapeCut β (n i) (l i)
    let e i := shapeSlack β C (T i) lo
    (∀ᶠ i in atTop,0<T i ∧ 0≤e i ∧ e i≤1/2) ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun i => (covRows β C (T i) (l i):ℝ)/(n i:ℝ)) atTop (𝓝 0) := by
  let T i := weakShapeCut β (n i) (l i)
  obtain ⟨hT,he,hr⟩ := weak_shape_rates hb hC hL hn hx
  have he' : Tendsto (fun i => shapeSlack β C (T i) lo) atTop (𝓝 0) := by
    simpa only [shapeSlack,mul_zero,zero_div,T] using (he.const_mul 12).div_const lo
  refine ⟨?_,he',hr⟩
  filter_upwards [hT,he'.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with i hi hi'
  exact ⟨zero_lt_one.trans_le hi,shapeSlack_nonneg hC (zero_lt_one.trans_le hi) hlo,hi'⟩

private theorem contact_parameters {l : ℕ→ℝ} {n : ℕ→ℕ} {β C lo s : ℝ} (hb : 0<β) (hC : 0≤C) (hlo : 0<lo)
    (hs : 4+2/β≤s) (hL : Tendsto l atTop atTop) (hg : Tendsto (fun i => l i^s/(n i:ℝ)) atTop (𝓝 0)) :
    let T i := contactShapeCut β (l i)
    let e i := shapeSlack β C (T i) lo
    (∀ᶠ i in atTop,0<T i ∧ 0≤e i ∧ e i≤1/2) ∧ Tendsto (fun i => l i*e i) atTop (𝓝 0) ∧
      Tendsto (fun i => l i*((covRows β C (T i) (l i):ℝ)/(n i:ℝ))) atTop (𝓝 0) := by
  let T i := contactShapeCut β (l i)
  obtain ⟨hT,he,hr⟩ := contact_shape_rates hb hC hs hL hg
  have he' : Tendsto (fun i => l i*shapeSlack β C (T i) lo) atTop (𝓝 0) := by
    have H := (he.const_mul 12).div_const lo
    simp only [mul_zero,zero_div] at H
    exact H.congr (fun i => by dsimp [shapeSlack,T];ring)
  have he₀ : Tendsto (fun i => shapeSlack β C (T i) lo) atTop (𝓝 0) := by
    apply (he'.div_atTop hL).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with i hi;field_simp [hi.ne']
  refine ⟨?_,he',hr⟩
  filter_upwards [hT,he₀.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with i hi hi'
  exact ⟨zero_lt_one.trans_le hi,shapeSlack_nonneg hC (zero_lt_one.trans_le hi) hlo,hi'⟩

private theorem rows_fit {n r c : ℕ→ℕ} (hn : ∀ᶠ i in atTop,0<n i)
    (hr : Tendsto (fun i => (r i:ℝ)/(n i:ℝ)) atTop (𝓝 0))
    (hc : Tendsto (fun i => (c i:ℝ)/(n i:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,r i+c i≤n i := by
  have H : Tendsto (fun i => ((r i+c i:ℕ):ℝ)/(n i:ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add,add_div,add_zero] using hr.add hc
  exact (remaining_ratio hn H).1.mono fun _ hi => hi.le

private theorem drop_exponent {L f : ℕ→ℝ} (hL : Tendsto L atTop atTop)
    (hf : Tendsto (fun i => L i*f i) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  apply (hf.div_atTop hL).congr'
  filter_upwards [hL.eventually_gt_atTop 0] with i hi
  field_simp [hi.ne']

theorem scheduled_polynomial_weak {d n : ℕ→ℕ} {L : ℕ→ℝ} {D ν K lo top : ℝ} (hD : 0≤D) (hν : 0<ν) (hK : 0≤K)
    (hlo : 0<lo) (htop : 0≤top) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop,0<n i) (hd₀ : ∀ᶠ i in atTop,0<d i)
    (hd : ∀ᶠ i in atTop,((d i*3:ℕ):ℝ)≤D*L i) (hx : Tendsto (fun i => L i/(n i:ℝ)) atTop (𝓝 0))
    (hg : Tendsto (fun i => L i*((d i*3:ℕ):ℝ)^(1+1/ν)/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ T₀ T e : ℕ→ℝ, Tendsto (fun i => e i/L i) atTop (𝓝 0) ∧
      Tendsto (fun i => shapeSlack (polyBeta ν) (shapeMoment (2+ν) K top) (T₀ i) lo) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, UnknownPolyAt (d i) (n i) (L i) ν K lo top (T₀ i) (T i) (e i) ∧
        covRows (polyBeta ν) (shapeMoment (2+ν) K top) (T₀ i) (L i)+centerRows (d i*3) (L i)≤n i := by
  let β := polyBeta ν
  let C := shapeMoment (2+ν) K top
  let T₀ i := weakShapeCut β (n i) (L i)
  let η i := shapeSlack β C (T₀ i) lo
  have hC : 0≤C := by dsimp [C,shapeMoment];positivity
  obtain ⟨hpar,hη,hr⟩ := weak_parameters (polyBeta_bounds hν).1 hC hlo hL hn hx
  obtain ⟨T,e,he,H⟩ := physical_polynomial_weak (K := 2^(2+ν)*K) hD hν (by positivity) hL hn
    (hd₀.mono fun _ hi => Nat.mul_pos hi (by decide)) hd (hpar.mono fun _ h => mul_nonneg (by norm_num : (0:ℝ)≤2) h.2.1)
    (by simpa only [mul_zero] using hη.const_mul 2) hr hg
  refine ⟨T₀,T,e,he,hη,?_⟩
  have hf := rows_fit hn hr (center_weak_fraction hν hL (hd₀.mono fun _ hi => Nat.mul_pos hi (by decide)) hd hg)
  filter_upwards [hpar,H,hf] with i hi h hiFit
  exact ⟨unknown_poly_at hν hK hlo htop hi.1 hi.2.2 h,hiFit⟩

theorem scheduled_polynomial_contact {d n : ℕ→ℕ} {L : ℕ→ℝ} {D ν K lo top : ℝ} (hD : 0≤D) (hν : 0<ν) (hK : 0≤K)
    (hlo : 0<lo) (htop : 0≤top) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop,0<n i) (hd₀ : ∀ᶠ i in atTop,0<d i)
    (hd : ∀ᶠ i in atTop,((d i*3:ℕ):ℝ)≤D*L i)
    (hg : Tendsto (fun i => (L i)^(10+11/ν)/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ T₀ T e : ℕ→ℝ, Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun i => L i*shapeSlack (polyBeta ν) (shapeMoment (2+ν) K top) (T₀ i) lo) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, UnknownPolyAt (d i) (n i) (L i) ν K lo top (T₀ i) (T i) (e i) ∧
        covRows (polyBeta ν) (shapeMoment (2+ν) K top) (T₀ i) (L i)+centerRows (d i*3) (L i)≤n i := by
  let β := polyBeta ν
  let C := shapeMoment (2+ν) K top
  let T₀ i := contactShapeCut β (L i)
  have hC : 0≤C := by dsimp [C,shapeMoment];positivity
  have hb := polyBeta_bounds hν
  obtain ⟨hpar,hη,hr⟩ := contact_parameters hb.1 hC hlo hb.2.2.2 hL hg
  have Hη : Tendsto (fun i => L i*(2*shapeSlack β C (T₀ i) lo)) atTop (𝓝 0) := by
    simpa only [mul_left_comm (2:ℝ),mul_zero,β,C,T₀] using hη.const_mul 2
  obtain ⟨T,e,he,H⟩ := physical_polynomial_strong (K := 2^(2+ν)*K) hD hν (by positivity) hL hn
    (hd₀.mono fun _ hi => Nat.mul_pos hi (by decide)) hd (hpar.mono fun _ h => mul_nonneg (by norm_num : (0:ℝ)≤2) h.2.1) Hη hr hg
  refine ⟨T₀,T,e,he,hη,?_⟩
  have hs : 3≤10+11/ν := by have := div_pos (by norm_num : (0:ℝ)<11) hν;linarith
  have hf := rows_fit hn (drop_exponent hL hr)
    (drop_exponent hL (center_contact_fraction hD hs hL (hd₀.mono fun _ hi => Nat.mul_pos hi (by decide)) hd hg))
  filter_upwards [hpar,H,hf] with i hi h hiFit
  exact ⟨unknown_poly_at hν hK hlo htop hi.1 hi.2.2 h,hiFit⟩

theorem scheduled_exponential_weak {d n : ℕ→ℕ} {L : ℕ→ℝ} {D K lo top : ℝ} (hD : 0≤D)
    (hlo : 0<lo) (htop : 0≤top) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop,0<n i)
    (hd : ∀ᶠ i in atTop,((d i*3:ℕ):ℝ)≤D*L i) (hg : Tendsto (fun i => L i/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ T₀ e : ℕ→ℝ, Tendsto (fun i => e i/L i) atTop (𝓝 0) ∧
      Tendsto (fun i => shapeSlack 1 (shapeMoment 4 (expFourth K) top) (T₀ i) lo) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, UnknownExpAt (d i) (n i) (L i) K lo top (T₀ i) (e i) ∧
        covRows 1 (shapeMoment 4 (expFourth K) top) (T₀ i) (L i)≤n i := by
  let C := shapeMoment 4 (expFourth K) top
  let T₀ i := weakShapeCut 1 (n i) (L i)
  have hC : 0≤C := by dsimp [C,shapeMoment,expFourth,expMomentConstant];positivity
  obtain ⟨hpar,hη,hr⟩ := weak_parameters (β := 1) zero_lt_one hC hlo hL hn hg
  obtain ⟨e,he,H⟩ := physical_exponential_weak (K := K*2) hD hL hn hd (hpar.mono fun _ h => mul_nonneg (by norm_num : (0:ℝ)≤2) h.2.1)
    (by simpa only [mul_zero] using hη.const_mul 2) hr hg
  refine ⟨T₀,e,he,hη,?_⟩
  have hf := (remaining_ratio hn hr).1.mono (fun _ hi => hi.le)
  filter_upwards [hpar,H,hf] with i hi h hiFit
  exact ⟨unknown_exp_at hlo htop hi.1 hi.2.2 h,hiFit⟩

theorem scheduled_exponential_contact {d n : ℕ→ℕ} {L : ℕ→ℝ} {D K lo top : ℝ} (hD : 0≤D)
    (hlo : 0<lo) (htop : 0≤top) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop,0<n i)
    (hd : ∀ᶠ i in atTop,((d i*3:ℕ):ℝ)≤D*L i) (hg : Tendsto (fun i => (L i)^9/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ T₀ e : ℕ→ℝ, Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun i => L i*shapeSlack 1 (shapeMoment 4 (expFourth K) top) (T₀ i) lo) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, UnknownExpAt (d i) (n i) (L i) K lo top (T₀ i) (e i) ∧
        covRows 1 (shapeMoment 4 (expFourth K) top) (T₀ i) (L i)≤n i := by
  let C := shapeMoment 4 (expFourth K) top
  let T₀ i := contactShapeCut 1 (L i)
  have hC : 0≤C := by dsimp [C,shapeMoment,expFourth,expMomentConstant];positivity
  have hs : Tendsto (fun i => (L i)^(9:ℝ)/(n i:ℝ)) atTop (𝓝 0) := by norm_cast
  obtain ⟨hpar,hη,hr⟩ := contact_parameters (β := 1) zero_lt_one hC hlo (by norm_num : (4:ℝ)+2/1≤9) hL hs
  have Hη : Tendsto (fun i => L i*(2*shapeSlack 1 C (T₀ i) lo)) atTop (𝓝 0) := by
    simpa only [mul_left_comm (2:ℝ),mul_zero,C,T₀] using hη.const_mul 2
  obtain ⟨e,he,H⟩ := physical_exponential_strong (K := K*2) hD hL hn hd (hpar.mono fun _ h => mul_nonneg (by norm_num : (0:ℝ)≤2) h.2.1) Hη hr hg
  refine ⟨T₀,e,he,hη,?_⟩
  have hf := (remaining_ratio hn (drop_exponent hL hr)).1.mono (fun _ hi => hi.le)
  filter_upwards [hpar,H,hf] with i hi h hiFit
  exact ⟨unknown_exp_at hlo htop hi.1 hi.2.2 h,hiFit⟩

theorem unknown_polynomial_weak {d n : ℕ→ℕ} {L : ℕ→ℝ} {D ν K lo top : ℝ} (hD : 0≤D) (hν : 0<ν) (hK : 0≤K)
    (hlo : 0<lo) (htop : 0≤top) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop,0<n i) (hd₀ : ∀ᶠ i in atTop,0<d i)
    (hd : ∀ᶠ i in atTop,((d i*3:ℕ):ℝ)≤D*L i) (hx : Tendsto (fun i => L i/(n i:ℝ)) atTop (𝓝 0))
    (hg : Tendsto (fun i => L i*((d i*3:ℕ):ℝ)^(1+1/ν)/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ T₀ T e : ℕ→ℝ, Tendsto (fun i => e i/L i) atTop (𝓝 0) ∧
      Tendsto (fun i => shapeSlack (polyBeta ν) (shapeMoment (2+ν) K top) (T₀ i) lo) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, UnknownPolyAt (d i) (n i) (L i) ν K lo top (T₀ i) (T i) (e i) := by
  obtain ⟨T₀,T,e,he,hη,H⟩ := scheduled_polynomial_weak hD hν hK hlo htop hL hn hd₀ hd hx hg
  exact ⟨T₀,T,e,he,hη,H.mono fun _ h => h.1⟩

theorem unknown_polynomial_contact {d n : ℕ→ℕ} {L : ℕ→ℝ} {D ν K lo top : ℝ} (hD : 0≤D) (hν : 0<ν) (hK : 0≤K)
    (hlo : 0<lo) (htop : 0≤top) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop,0<n i) (hd₀ : ∀ᶠ i in atTop,0<d i)
    (hd : ∀ᶠ i in atTop,((d i*3:ℕ):ℝ)≤D*L i)
    (hg : Tendsto (fun i => (L i)^(10+11/ν)/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ T₀ T e : ℕ→ℝ, Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun i => L i*shapeSlack (polyBeta ν) (shapeMoment (2+ν) K top) (T₀ i) lo) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, UnknownPolyAt (d i) (n i) (L i) ν K lo top (T₀ i) (T i) (e i) := by
  obtain ⟨T₀,T,e,he,hη,H⟩ := scheduled_polynomial_contact hD hν hK hlo htop hL hn hd₀ hd hg
  exact ⟨T₀,T,e,he,hη,H.mono fun _ h => h.1⟩

theorem unknown_exponential_weak {d n : ℕ→ℕ} {L : ℕ→ℝ} {D K lo top : ℝ} (hD : 0≤D)
    (hlo : 0<lo) (htop : 0≤top) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop,0<n i)
    (hd : ∀ᶠ i in atTop,((d i*3:ℕ):ℝ)≤D*L i) (hg : Tendsto (fun i => L i/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ T₀ e : ℕ→ℝ, Tendsto (fun i => e i/L i) atTop (𝓝 0) ∧
      Tendsto (fun i => shapeSlack 1 (shapeMoment 4 (expFourth K) top) (T₀ i) lo) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, UnknownExpAt (d i) (n i) (L i) K lo top (T₀ i) (e i) := by
  obtain ⟨T₀,e,he,hη,H⟩ := scheduled_exponential_weak hD hlo htop hL hn hd hg
  exact ⟨T₀,e,he,hη,H.mono fun _ h => h.1⟩

theorem unknown_exponential_contact {d n : ℕ→ℕ} {L : ℕ→ℝ} {D K lo top : ℝ} (hD : 0≤D)
    (hlo : 0<lo) (htop : 0≤top) (hL : Tendsto L atTop atTop) (hn : ∀ᶠ i in atTop,0<n i)
    (hd : ∀ᶠ i in atTop,((d i*3:ℕ):ℝ)≤D*L i) (hg : Tendsto (fun i => (L i)^9/(n i:ℝ)) atTop (𝓝 0)) :
    ∃ T₀ e : ℕ→ℝ, Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun i => L i*shapeSlack 1 (shapeMoment 4 (expFourth K) top) (T₀ i) lo) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, UnknownExpAt (d i) (n i) (L i) K lo top (T₀ i) (e i) := by
  obtain ⟨T₀,e,he,hη,H⟩ := scheduled_exponential_contact hD hlo htop hL hn hd hg
  exact ⟨T₀,e,he,hη,H.mono fun _ h => h.1⟩

end
end ConfidenceBalls.Raw
