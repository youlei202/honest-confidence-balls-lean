module

public import ConfidenceBalls.ContactJumpRegistryLift
public import ConfidenceBalls.GaussianRegistryTheorem
public import ConfidenceBalls.GaussianLabelLeft
public import ConfidenceBalls.GaussianRevealedGLS

/-! A gap between a feasible two-face contact witness and the revealed
Gaussian upper bound gives a downward jump in the actual fixed-shell
minimax profile. Bias here is in squared units. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Matrix Set Real Filter MultiGaussian MultiFace TraceGaussian LabelReflection
open scoped Matrix Topology

noncomputable section

def fixedProfile (Γ : Full (Fin 2)) (i j : Fin 2) (B : ℝ) :=
  if B<threshold Γ 1 i j then closedCurve (diffCov Γ) 1 B i j else oneProgram (diffCov Γ) 1 B i

def leftValue (Γ : Full (Fin 2)) (i j : Fin 2) := closedCurve (diffCov Γ) 1 (threshold Γ 1 i j) i j

def oracleHeight (Γ : Full (Fin 2)) (i : Fin 2) := Radial.upperRadius 1 0 1*Gram.value (design Γ (freeFace i))

def DownwardJump (F : ℝ→ℝ) (x : ℝ) : Prop := ∃z, F x<z ∧ Tendsto F (𝓝[<] x) (𝓝 z)

private theorem canonical_dimension : Tendsto (fun n : ℕ=>(n:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using (div_self (Nat.cast_ne_zero.mpr hn.ne')).symm

theorem fixedProfile_limit (d : ℕ→ℕ) (N L : ℕ→ℝ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 1)) (hN : ∀n,0<N n)
    (hd : ∃D : ℝ,∀ᶠ n in atTop, |(d n:ℝ)-L n|≤D) {Γ : Full (Fin 2)} (hΓ : Γ.PosDef)
    (i j : Fin 2) (hij : i≠j) {B : ℝ} (hb : 0≤B) :
    Tendsto (fun n=>rawSquared (d n) (N n) (L n) Γ i j B) atTop (𝓝 (fixedProfile Γ i j B)) := by
  apply registry_squared_limit d N L (fun _=>B) zero_lt_one hL hv hN hΓ i j hij (fun _=>hb)
  by_cases he : B=threshold Γ 1 i j
  · subst B
    refine Or.inr (Or.inl ⟨?_,by simp [fixedProfile]⟩)
    obtain ⟨D,hD⟩:=hd
    exact ⟨D,by filter_upwards [hD] with n hn;simpa using hn⟩
  · exact Or.inl ⟨B,tendsto_const_nhds,he,rfl⟩

theorem oracleHeight_continuous {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i : Fin 2) :
    ContinuousAt (fun X=>oracleHeight X i) Γ := by
  let d (X : Full (Fin 2)):=design X (freeFace i)
  have hc : Continuous d := by unfold d design Matrix.submatrix;fun_prop
  have hp : (d Γ).PosDef := hΓ.submatrix (incl_injective _)
  have hi : ContinuousAt (fun x=>(d x)⁻¹) Γ := (continuousAt_matrix_inv (d Γ) (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hp.det_pos.ne')).comp hc.continuousAt
  have hc' : Continuous (fun M : Full (freeFace i)=>Gram.loss M 1) := by unfold Gram.loss Matrix.mulVec dotProduct;fun_prop
  have hs : ContinuousAt (fun x=>Gram.precision (d x)) Γ := hc'.continuousAt.comp hi
  exact continuousAt_const.mul (hs.inv₀ (Gram.precision_pos hp).ne')

theorem revealed_bounded {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i : Fin 2) {B : ℝ} (hb : 0≤B) :
    oneProgram (diffCov Γ) 1 B i≤oracleHeight Γ i := by
  have hg : (diffCov Γ).PosDef := congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  rw [←Revealed.finite_value id (fun n=>(n:ℝ)) zero_lt_one tendsto_natCast_atTop_atTop canonical_dimension hg i hb,
    oracleHeight,←Revealed.pair_gls hΓ i 1]
  exact Revealed.scalar_cap hg i zero_lt_one B

theorem revealed_continuous_positive {G : Full (Fin 2)} (hG : G.PosDef) (i : Fin 2) {B : ℝ} (hB : 0<B) :
    ContinuousAt (fun b=>oneProgram G 1 b i) B := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro b hb
  let bs (n : ℕ):=max 0 (b n)
  have hbs : Tendsto bs atTop (𝓝 B) := by simpa only [bs,max_eq_right hB.le] using (tendsto_const_nhds (x:=(0:ℝ))).max hb
  have H:=scalar_finite id (fun n=>(n:ℝ)) bs zero_lt_one tendsto_natCast_atTop_atTop canonical_dimension hG i (fun _=>le_max_left ..) hbs
  apply H.congr'
  filter_upwards [hb.eventually (le_mem_nhds hB)] with n hn
  change Revealed.scalarProfile G 1 i (max 0 (b n))=oneProgram G 1 (b n) i
  rw [max_eq_right hn,Revealed.finite_value id (fun k=>(k:ℝ)) zero_lt_one tendsto_natCast_atTop_atTop canonical_dimension hG i hn]

theorem fixedProfile_left {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j) :
    Tendsto (fixedProfile Γ i j) (𝓝[<] (threshold Γ 1 i j)) (𝓝 (leftValue Γ i j)) := by
  let G:=diffCov Γ
  let b₀:=threshold Γ 1 i j
  have hg : G.PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  have hb₀ : 0<b₀:=(paper_contact_geometry (hg.submatrix (Option.some_injective (Fin 2))) zero_lt_one i j hij).1
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro b hb
  have ht : Tendsto b atTop (𝓝 b₀) := hb.mono_right nhdsWithin_le_nhds
  have hl : ∀ᶠ n in atTop,b n<b₀ := hb.eventually self_mem_nhdsWithin
  have h := closed_left_limit hg zero_lt_one hb₀ (twoFaces i j) i b ht (hl.mono (fun _ hn=>hn.le))
  rw [two_value_formula (0:FactorIndex) hg zero_lt_one hb₀.le i j] at h
  apply h.congr'
  filter_upwards [hl,ht.eventually (le_mem_nhds hb₀)] with n hn hn'
  change labelValue FactorIndex G (twoFaces i j) (freeFace i) 1 (spike (b n) (registry i))=fixedProfile Γ i j (b n)
  rw [fixedProfile,ite_eq_left hn,two_value_formula (0:FactorIndex) hg zero_lt_one hn' i j];rfl

theorem fixed_downward_of_gap {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j)
    (gap : oracleHeight Γ i<contactWitness 1 (diffCov Γ) i j) :
    DownwardJump (fixedProfile Γ i j) (threshold Γ 1 i j) := by
  let G:=diffCov Γ
  have hg : G.PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  have hp := (paper_contact_geometry (hg.submatrix (Option.some_injective (Fin 2))) zero_lt_one i j hij).1
  refine ⟨leftValue Γ i j,?_,fixedProfile_left hΓ i j hij⟩
  rw [fixedProfile,ite_eq_right (lt_irrefl _)]
  exact ((revealed_bounded hΓ i hp.le).trans_lt gap).trans_le ((contactWitness_le hg zero_lt_one i j hij).trans (le_max_right ..))

theorem common_downward_of_gap {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) {i j : Fin 2} (hij : i≠j)
    (sep : threshold Γ 1 j i<threshold Γ 1 i j)
    (gap : max (oracleHeight Γ i) (oracleHeight Γ j)<contactWitness 1 (diffCov Γ) i j) :
    DownwardJump (fun x=>max (fixedProfile Γ i j x) (fixedProfile Γ j i x)) (threshold Γ 1 i j) := by
  let G:=diffCov Γ
  let b:=threshold Γ 1 i j
  have hg : G.PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  have hp : 0<b := (paper_contact_geometry (hg.submatrix (Option.some_injective (Fin 2))) zero_lt_one i j hij).1
  have hc : Tendsto (fixedProfile Γ j i) (𝓝[<] b) (𝓝 (oneProgram G 1 b j)) := by
    apply ((revealed_continuous_positive hg j hp).tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsLT sep] with z hz
    exact (ite_eq_right hz.1.not_gt).symm
  refine ⟨max (leftValue Γ i j) (oneProgram G 1 b j),?_,(fixedProfile_left hΓ i j hij).max hc⟩
  have hval : contactWitness 1 G i j≤leftValue Γ i j := (contactWitness_le hg zero_lt_one i j hij).trans (le_max_right ..)
  change max (fixedProfile Γ i j b) (fixedProfile Γ j i b)<_
  rw [fixedProfile,ite_eq_right (lt_irrefl _),fixedProfile,ite_eq_right sep.not_gt]
  exact ((max_le_max (revealed_bounded hΓ i hp.le) (revealed_bounded hΓ j hp.le)).trans_lt gap).trans_le (hval.trans (le_max_left ..))

end
end ConfidenceBalls.Contact
