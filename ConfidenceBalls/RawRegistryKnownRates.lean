module

public import ConfidenceBalls.RawRegistryKnownLimits

/-! The known-covariance conclusions of Theorem 8 under each of its four
sample-size regimes, for the actual iid observations. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def KnownResult (contact : Prop) (d n : ℕ→ℕ) (L : ℕ→ℝ) (τ : ℝ) (Γ : Full (Fin 2))
    (moment : (t : ℕ)→Measure (V (d t*3))→Prop) (family : (t : ℕ)→Set (StudyDesign (d t))) (i j : Fin 2) : Prop :=
  IidUpper contact d n L τ Γ moment family i j ∧ IidProfile contact d n L τ Γ moment family i j

theorem registry_dimensions (d : ℕ→ℕ) (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) :
    (∀ᶠ t in atTop,0<d t) ∧ ∃D≥0,∀ᶠ t in atTop,((d t*3:ℕ):ℝ)≤D*L t := by
  refine ⟨?_,3*(τ+1),by positivity,?_⟩
  · have hh:=SingleLower.dimension_tendsto d L hτ hL hv
    filter_upwards [hh.eventually_gt_atTop 0] with t ht
    exact_mod_cast ht
  · filter_upwards [hv.eventually (gt_mem_nhds (show τ<τ+1 by linarith)),hL.eventually_gt_atTop 0] with t ht hl
    have hh:=(div_lt_iff₀ hl).mp ht
    push_cast;linarith

theorem registry_level_add (L : ℕ→ℝ) (hL : Tendsto L atTop atTop) :
    Tendsto (fun t=>(L t+log 4)/L t) atTop (𝓝 1) ∧ boundedLevel L (fun t=>L t+log 4) := by
  have hh : Tendsto (fun t=>log 4/L t) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hL
  refine ⟨?_,|log 4|,Eventually.of_forall (fun t=>by rw [add_sub_cancel_left])⟩
  have hn:=(tendsto_const_nhds (x:=(1:ℝ))).add hh
  rw [add_zero] at hn
  apply hn.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with t ht
  rw [add_div,div_self ht.ne']

theorem known_from_schedule (contact : Prop) (d n : ℕ→ℕ) (L l η : ℕ→ℝ) {τ lo top : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hr : Tendsto (fun t=>l t/L t) atTop (𝓝 1)) (hlevel : contact→boundedLevel L l)
    (hn : ∀t,0<n t) {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j)
    (moment : (t : ℕ)→Measure (V (d t*3))→Prop) (family : (t : ℕ)→Set (StudyDesign (d t))) (p₀ : (t : ℕ)→family t)
    (hshape : ∀t,∀p : family t,BoundedStudy p.val lo top) (hsame : ∀t,∀p : family t,block p.val=Γ)
    (hGaussian : ∀t,moment t (stdGaussian (V (d t*3))))
    (hSchedule : ∀ᶠ t in atTop,OriginalBands.{0,0} (d t) (n t) (moment t) lo top (η t) (L t) (l t)) :
    KnownResult contact d n L τ Γ moment family i j := by
  have hu:=known_upper contact d n L l η hτ hL hv hr hlevel hn hΓ i j hij moment family p₀ hshape hsame hSchedule
  exact ⟨hu,profile_of_known_upper contact d n L hτ hL hv hn hΓ i j hij moment family hsame hGaussian hu⟩

theorem known_exponential_weak (d n : ℕ→ℕ) (L : ℕ→ℝ) {τ K lo top : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hn : ∀t,0<n t) (hlo : 0<lo) (htop : 0≤top)
    (hg : Tendsto (fun t=>L t/(n t:ℝ)) atTop (𝓝 0))
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j)
    (family : (t : ℕ)→Set (StudyDesign (d t))) (p₀ : (t : ℕ)→family t) (hshape : ∀t,∀p : family t,BoundedStudy p.val lo top)
    (hsame : ∀t,∀p : family t,block p.val=Γ) (hGaussian : ∀t,ExponentialRow (stdGaussian (V (d t*3))) K) :
    KnownResult False d n L τ Γ (fun _ P=>ExponentialRow P K) family i j := by
  obtain ⟨hd,D,hD,hd'⟩:=registry_dimensions d L hτ hL hv
  obtain ⟨η,l,_,hr,hcal⟩:=original_exponential_weak.{0,0} (K:=K) hD hlo htop hL (Eventually.of_forall hn) hd hd' hg
  exact known_from_schedule False d n L _ η hτ hL hv hr (fun h=>h.elim) hn hΓ i j hij _ family p₀ hshape hsame hGaussian hcal

theorem known_exponential_contact (d n : ℕ→ℕ) (L : ℕ→ℝ) {τ K lo top : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hn : ∀t,0<n t) (hlo : 0<lo) (htop : 0≤top)
    (hg : Tendsto (fun t=>(L t)^9/(n t:ℝ)) atTop (𝓝 0))
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j)
    (family : (t : ℕ)→Set (StudyDesign (d t))) (p₀ : (t : ℕ)→family t) (hshape : ∀t,∀p : family t,BoundedStudy p.val lo top)
    (hsame : ∀t,∀p : family t,block p.val=Γ) (hGaussian : ∀t,ExponentialRow (stdGaussian (V (d t*3))) K) :
    KnownResult True d n L τ Γ (fun _ P=>ExponentialRow P K) family i j := by
  obtain ⟨hd,D,hD,hd'⟩:=registry_dimensions d L hτ hL hv
  obtain ⟨η,_,hcal⟩:=original_exponential_contact.{0,0} (K:=K) hD hlo htop hL (Eventually.of_forall hn) hd hd' hg
  exact known_from_schedule True d n L _ η hτ hL hv (registry_level_add L hL).1 (fun _=>(registry_level_add L hL).2) hn hΓ i j hij _ family p₀ hshape hsame hGaussian hcal

theorem known_polynomial_weak (d n : ℕ→ℕ) (L : ℕ→ℝ) {τ ν K lo top : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hn : ∀t,0<n t) (hν : 0<ν) (hK : 0≤K) (hlo : 0<lo) (htop : 0≤top)
    (hx : Tendsto (fun t=>L t/(n t:ℝ)) atTop (𝓝 0))
    (hg : Tendsto (fun t=>L t*((d t*3:ℕ):ℝ)^(1+1/ν)/(n t:ℝ)) atTop (𝓝 0))
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j)
    (family : (t : ℕ)→Set (StudyDesign (d t))) (p₀ : (t : ℕ)→family t) (hshape : ∀t,∀p : family t,BoundedStudy p.val lo top)
    (hsame : ∀t,∀p : family t,block p.val=Γ) (hGaussian : ∀t,PolynomialRow (stdGaussian (V (d t*3))) (2+ν) K) :
    KnownResult False d n L τ Γ (fun _ P=>PolynomialRow P (2+ν) K) family i j := by
  obtain ⟨hd,D,hD,hd'⟩:=registry_dimensions d L hτ hL hv
  obtain ⟨η,l,_,hr,hcal⟩:=original_polynomial_weak.{0,0} (K:=K) hD hν hK hlo htop hL (Eventually.of_forall hn) hd hd' hx hg
  exact known_from_schedule False d n L _ η hτ hL hv hr (fun h=>h.elim) hn hΓ i j hij _ family p₀ hshape hsame hGaussian hcal

theorem known_polynomial_contact (d n : ℕ→ℕ) (L : ℕ→ℝ) {τ ν K lo top : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun t=>(d t:ℝ)/L t) atTop (𝓝 τ)) (hn : ∀t,0<n t) (hν : 0<ν) (hK : 0≤K) (hlo : 0<lo) (htop : 0≤top)
    (hg : Tendsto (fun t=>(L t)^(10+11/ν)/(n t:ℝ)) atTop (𝓝 0))
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j)
    (family : (t : ℕ)→Set (StudyDesign (d t))) (p₀ : (t : ℕ)→family t) (hshape : ∀t,∀p : family t,BoundedStudy p.val lo top)
    (hsame : ∀t,∀p : family t,block p.val=Γ) (hGaussian : ∀t,PolynomialRow (stdGaussian (V (d t*3))) (2+ν) K) :
    KnownResult True d n L τ Γ (fun _ P=>PolynomialRow P (2+ν) K) family i j := by
  obtain ⟨hd,D,hD,hd'⟩:=registry_dimensions d L hτ hL hv
  obtain ⟨η,_,hcal⟩:=original_polynomial_contact.{0,0} (K:=K) hD hν hK hlo htop hL (Eventually.of_forall hn) hd hd' hg
  exact known_from_schedule True d n L _ η hτ hL hv (registry_level_add L hL).1 (fun _=>(registry_level_add L hL).2) hn hΓ i j hij _ family p₀ hshape hsame hGaussian hcal

end
end ConfidenceBalls.Raw.Registry
