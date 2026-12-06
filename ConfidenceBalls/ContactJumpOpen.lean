module

public import ConfidenceBalls.ContactJumpLiftWorked
public import ConfidenceBalls.ContactJumpPopulation
public import ConfidenceBalls.WorkedCurve

/-! The two label jumps and the common jump persist under perturbations
of the worked positive definite study covariance. -/

@[expose] public section

namespace ConfidenceBalls.Worked

open Matrix Set Real Filter MultiGaussian MultiFace TraceGaussian Contact Contact.Peak Contact.Diagnostic
open scoped Matrix Topology

noncomputable section

def perturbedCurve (Γ : Full (Fin 2)) (f : Bool) (c : ℝ) :=
  fixedProfile Γ (coord f) (coord (!f)) (c^2)

def identification (Γ : Full (Fin 2)) (f : Bool) := √(threshold Γ 1 (coord f) (coord (!f)))

theorem perturbed_limit (d : ℕ→ℕ) (N L : ℕ→ℝ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 1)) (hN : ∀n,0<N n)
    (hd : ∃D : ℝ,∀ᶠ n in atTop, |(d n:ℝ)-L n|≤D) {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (f : Bool) (c : ℝ) :
    Tendsto (fun n=>rawSquared (d n) (N n) (L n) Γ (coord f) (coord (!f)) (c^2)) atTop (𝓝 (perturbedCurve Γ f c)) :=
  fixedProfile_limit d N L hL hv hN hd hΓ _ _ (coord_ne f) (sq_nonneg _)

theorem jump_sqrt {F : ℝ→ℝ} {b : ℝ} (hb : 0<b) (h : DownwardJump F b) : DownwardJump (fun c=>F (c^2)) (√b) := by
  obtain ⟨z,hz,hl⟩:=h
  have hh : Tendsto (fun x : ℝ=>x^2) (𝓝[<] √b) (𝓝[<] b) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [sq_sqrt hb.le] using ((continuous_pow 2).continuousAt (x:=√b)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (√b)))
    · filter_upwards [Ioo_mem_nhdsLT (sqrt_pos.mpr hb)] with x hx
      exact ((sq_lt_sq₀ hx.1.le (sqrt_nonneg _)).mpr hx.2).trans_eq (sq_sqrt hb.le)
  exact ⟨z,by simpa only [sq_sqrt hb.le] using hz,hl.comp hh⟩

private theorem base_oracle (f : Bool) : oracleHeight study (coord f)<1 := by
  have ht:=pure_escape f (b:=fun n=>(n:ℝ)) (fun _=>Nat.cast_nonneg _) tendsto_natCast_atTop_atTop
  have hc : oracleHeight study (coord f)≤(if f then 0.539 else 0.751) :=
    le_of_tendsto ht (Eventually.of_forall (fun n=>pure_cap f n))
  cases f <;> norm_num at hc ⊢ <;> linarith

theorem open_jumps :
    ∃ U : Set (Full (Fin 2)), IsOpen U ∧ study∈U ∧ ∀Γ∈U, Γ.PosDef →
      identification Γ false < identification Γ true ∧
      (∀f,DownwardJump (perturbedCurve Γ f) (identification Γ f)) ∧
      DownwardJump (fun c=>max (perturbedCurve Γ true c) (perturbedCurve Γ false c)) (identification Γ true) := by
  let S:={Γ : Full (Fin 2) | Γ.PosDef}
  let l:=𝓝[S] study
  let d (Γ : Full (Fin 2)):=MultiFace.diag (diffCov Γ)
  have gs : Tendsto id l (𝓝 study):=tendsto_id.mono_left nhdsWithin_le_nhds
  have hgs : ∀ᶠ Γ in l,Γ.PosDef := self_mem_nhdsWithin
  have diffc : Continuous (diffCov (ι:=Fin 2)) := by unfold diffCov;fun_prop
  have dc : Continuous d := by unfold d MultiFace.diag Matrix.submatrix diffCov;fun_prop
  have gn : Tendsto (diffCov (ι:=Fin 2)) l (𝓝 noise) := by rw [←original_covariance];exact diffc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hp (Γ : Full (Fin 2)) (hg : Γ.PosDef) : (diffCov Γ).PosDef:=congruence_posDef hg (delta_injective (ι:=Fin 2))
  have gd : (d study).PosDef := (hp study study_pos).submatrix (Option.some_injective _)
  have ge : ∀ᶠ Γ in l,(diffCov Γ).PosDef := hgs.mono hp
  have ds : Tendsto d l (𝓝 (d study)) := dc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he (f : Bool) : Tendsto (fun Γ=>threshold Γ 1 (coord f) (coord (!f))) l (𝓝 (threshold study 1 (coord f) (coord (!f)))) := by
    have hh:=design_contact_tendsto zero_lt_one gd (coord f) (coord (!f)) (coord_ne f)
      (vs:=fun _ : Full (Fin 2)=>1) (Gs:=d) tendsto_const_nhds ds (Eventually.of_forall (fun _=>zero_lt_one))
      (ge.mono (fun _ hg=>hg.submatrix (Option.some_injective _)))
    exact continuous_snd.continuousAt.tendsto.comp hh
  have ho : threshold study 1 (coord false) (coord (!false))<threshold study 1 (coord true) (coord (!true)) := by
    rw [threshold_eq,threshold_eq]
    have h₁:=registryOne
    have h₂:=registryTwo
    exact (sq_lt_sq₀ (contact_pos false).le (contact_pos true).le).mpr (by linarith only [h₁.1,h₂.2])
  have order:= (he false).eventually_lt (he true) ho
  have upper (f : Bool) : ∀ᶠ Γ in l,oracleHeight Γ (coord f)<1 :=
    ((oracleHeight_continuous study_pos (coord f)).tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (base_oracle f))
  have lower (f : Bool) : ∀ᶠ Γ in l,1<contactWitness 1 (diffCov Γ) (coord f) (coord (!f)) := by
    have hh := contactWitness_tendsto zero_lt_one noise_pos (coord f) (coord (!f)) (coord_ne f)
      (vs:=fun _ : Full (Fin 2)=>1) tendsto_const_nhds gn (Eventually.of_forall (fun _=>zero_lt_one)) ge
    exact hh.eventually (lt_mem_nhds ((by norm_num : (1:ℝ)<1.28).trans (base_contact_witness f)))
  let P (Γ : Full (Fin 2)) := identification Γ false < identification Γ true ∧
      (∀f,DownwardJump (perturbedCurve Γ f) (identification Γ f)) ∧
      DownwardJump (fun c=>max (perturbedCurve Γ true c) (perturbedCurve Γ false c)) (identification Γ true)
  have ev : ∀ᶠ Γ in l,P Γ := by
    filter_upwards [hgs,order,eventually_all.mpr upper,eventually_all.mpr lower] with Γ hΓ hor hup hlo
    have high (f : Bool) : 0<threshold Γ 1 (coord f) (coord (!f)) :=
      (paper_contact_geometry ((hp Γ hΓ).submatrix (Option.some_injective _)) zero_lt_one _ _ (coord_ne f)).1
    refine ⟨Real.sqrt_lt_sqrt (high false).le hor,fun f=>jump_sqrt (high f) (fixed_downward_of_gap hΓ _ _ (coord_ne f) ((hup f).trans (hlo f))),?_⟩
    exact jump_sqrt (high true) (common_downward_of_gap hΓ (coord_ne true) hor ((max_lt (hup true) (hup false)).trans (hlo true)))
  obtain ⟨V,hV,hsub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (show {Γ | P Γ}∈l from ev)
  obtain ⟨U,hUV,hU,hs⟩:=mem_nhds_iff.mp hV
  exact ⟨U,hU,hs,fun Γ hm hg=>hsub ⟨hUV hm,hg⟩⟩

end
end ConfidenceBalls.Worked
