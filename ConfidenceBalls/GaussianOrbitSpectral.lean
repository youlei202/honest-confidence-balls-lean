module

public import ConfidenceBalls.GaussianOrbitTruncation
public import ConfidenceBalls.GaussianOrbitRotation

/-! Compact approximation along any sequence of nominal Grams, even when
some eigenvalues diverge. Rotate to the eigenbasis, truncate in the limiting
design, and rotate the bounded Gram back into the original coordinates. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem orthogonal_subsequence (V : ℕ→Matrix ι ι ℝ)
    (hl : ∀n,(V n)ᵀ*V n=1) (hr : ∀n,V n*(V n)ᵀ=1) :
    ∃ U : Matrix ι ι ℝ,∃φ : ℕ→ℕ, StrictMono φ ∧ Tendsto (V ∘ φ) atTop (𝓝 U) ∧ Uᵀ*U=1 ∧ U*Uᵀ=1 := by
  have hc n : V n∈cube ι 1 := by
    apply (cube_iff ..).mpr
    intro i j
    have hh:=entry_le_gram (V n) i j
    change (V n i j)^2≤((V n)ᵀ*V n) j j at hh
    rw [hl,Matrix.one_apply_eq] at hh
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  obtain ⟨U,_,φ,hφ,hU⟩:=(compact_cube 1).tendsto_subseq hc
  refine ⟨U,φ,hφ,hU,?_,?_⟩
  · have hh:=((continuous_id.matrix_transpose.matrix_mul continuous_id : Continuous (fun X : Matrix ι ι ℝ=>Xᵀ*X)).continuousAt.tendsto.comp hU)
    exact tendsto_nhds_unique hh (by simpa only [Function.comp_def,id_eq,hl] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1 : Matrix ι ι ℝ)) atTop (𝓝 1)))
  · have hh:=((continuous_id.matrix_mul continuous_id.matrix_transpose : Continuous (fun X : Matrix ι ι ℝ=>X*Xᵀ)).continuousAt.tendsto.comp hU)
    exact tendsto_nhds_unique hh (by simpa only [Function.comp_def,id_eq,hr] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1 : Matrix ι ι ℝ)) atTop (𝓝 1)))

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_liftBasis : Continuous (liftBasis (ι := ι)) := by
  apply continuous_pi;intro i;apply continuous_pi;intro j
  cases i <;> cases j <;> first | exact continuous_const | exact (continuous_apply _).comp (continuous_apply _)

omit [DecidableEq ι] in
theorem continuous_rotateStudy (G : Full ι) : Continuous (fun U : Matrix ι ι ℝ=>rotateStudy U G) :=
  (continuous_liftBasis.matrix_mul continuous_const).matrix_mul continuous_liftBasis.matrix_transpose

omit [DecidableEq ι] in
theorem rotated_psd {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (V : Matrix ι ι ℝ) :
    (V*X*Vᵀ).PosSemidef:=by simpa only [conjTranspose_eq_transpose_of_trivial] using hX.mul_mul_conjTranspose_same V

theorem undo_diag {X V : Matrix ι ι ℝ} (h : Vᵀ*V=1) : Vᵀ*(V*X*Vᵀ)*(Vᵀ)ᵀ=X := by
  rw [Matrix.transpose_transpose]
  calc
    _=(Vᵀ*V)*X*(Vᵀ*V):=by simp only [Matrix.mul_assoc]
    _=_:=by rw [h,one_mul,mul_one]

omit [DecidableEq ι] in
theorem tendsto_rotated_matrices (W D : ℕ→Matrix ι ι ℝ) (U H : Matrix ι ι ℝ)
    (hw : Tendsto W atTop (𝓝 U)) (hd : Tendsto D atTop (𝓝 H)) :
    Tendsto (fun n=>W n*D n*(W n)ᵀ) atTop (𝓝 (U*H*Uᵀ)) := by
  let f (z : Matrix ι ι ℝ × Matrix ι ι ℝ):=z.1*z.2*z.1ᵀ
  have hf : Continuous f:=(continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_transpose
  exact Tendsto.comp (g := f) (f := fun n=>(W n,D n)) (hf.tendsto (U,H)) (hw.prodMk_nhds hd)

set_option maxHeartbeats 400000 in
theorem compact_approximation {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1)
    {τ ε : ℝ} (hτ : 0<τ) (hε : 0<ε) (B : ℕ→Matrix ι ι ℝ) (hp : ∀n,(B n).PosSemidef) :
    ∃φ : ℕ→ℕ,StrictMono φ ∧ ∃C : ℕ→Matrix ι ι ℝ,∃C₀ : Matrix ι ι ℝ,
      (∀n,(C n).PosSemidef ∧ (B (φ n)-C n).PosSemidef) ∧ Tendsto C atTop (𝓝 C₀) ∧
      ∀ᶠ n in atTop,configurationValue G τ (B (φ n))≤configurationValue G τ C₀+ε := by
  let e:=ε/3
  have he : 0<e:=div_pos hε (by norm_num)
  let V (n : ℕ) : Matrix ι ι ℝ:=(hp n).isHermitian.eigenvectorUnitary
  let x (n : ℕ):=(hp n).isHermitian.eigenvalues
  have hl n : (V n)ᵀ*V n=1:=unitary_left (hp n)
  have hr n : V n*(V n)ᵀ=1:=unitary_right (hp n)
  have hs n : B n=V n*diagonal (x n)*(V n)ᵀ:=spectral_factor (hp n)
  have hx n i : 0≤x n i:=(hp n).eigenvalues_nonneg i
  obtain ⟨U,φ,hφ,hu,huL,huR⟩:=orthogonal_subsequence V hl hr
  let Z (n : ℕ):=rotateStudy (V (φ n))ᵀ G
  let Z₀:=rotateStudy Uᵀ G
  have trL {W : Matrix ι ι ℝ} (h : W*Wᵀ=1) : (Wᵀ)ᵀ*Wᵀ=1:=by rwa [Matrix.transpose_transpose]
  have trR {W : Matrix ι ι ℝ} (h : Wᵀ*W=1) : Wᵀ*(Wᵀ)ᵀ=1:=by rwa [Matrix.transpose_transpose]
  have white {W : Matrix ι ι ℝ} (hw : Wᵀ*W=1) : diag (rotateStudy Wᵀ G)=1:=by rw [rotate_diag,hwhite,Matrix.mul_one,trR hw]
  have hZ n : (Z n).PosDef:=congruence_posDef hG (lift_orthogonal (trL (hr _)))
  have hZ₀ : Z₀.PosDef:=congruence_posDef hG (lift_orthogonal (trL huR))
  have hz : Tendsto Z atTop (𝓝 Z₀):=((continuous_rotateStudy G).comp continuous_id.matrix_transpose).continuousAt.tendsto.comp hu
  have hdes:=uniform_design_upper hZ₀ (white huL) Z hZ hz (fun _=>white (hl _))
    (fun n=>(rotate_anchor _ _).trans (rotate_anchor Uᵀ G).symm) hτ he
  obtain ⟨b,hb,hcut⟩:=truncate_diagonal hZ₀ (white huL) hτ he
  let D (n : ℕ):=diagonal (fun i=>min (x (φ n) i) b)
  have hd n : (D n).PosSemidef:=Matrix.PosSemidef.diagonal fun i=>le_min (hx _ i) hb
  have hsmall n : (diagonal (x (φ n))-D n).PosSemidef:=by
    dsimp only [D];rw [Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal fun i=>sub_nonneg.mpr (min_le_left _ _)
  have hbox n : D n∈cube ι b:=by
    apply (cube_iff ..).mpr
    intro i j
    by_cases hij : i=j
    · subst j;change |diagonal _ i i|≤b
      rw [diagonal_apply_eq,abs_of_nonneg (le_min (hx _ i) hb)]
      exact min_le_right _ _
    · simp [D,diagonal_apply_ne _ hij,hb]
  obtain ⟨D₀,_,ψ,hψ,hD⟩:=(compact_cube b).tendsto_subseq hbox
  let W (n : ℕ):=V (φ (ψ n))
  let C (n : ℕ):=W n*D (ψ n)*(W n)ᵀ
  let C₀:=U*D₀*Uᵀ
  have hw : Tendsto W atTop (𝓝 U):=hu.comp hψ.tendsto_atTop
  have hc : Tendsto C atTop (𝓝 C₀):=tendsto_rotated_matrices W (D ∘ ψ) U D₀ hw hD
  refine ⟨φ ∘ ψ,hφ.comp hψ,C,C₀,?_,hc,?_⟩
  · intro n
    refine ⟨rotated_psd (hd (ψ n)) (W n),?_⟩
    change (B (φ (ψ n))-W n*D (ψ n)*(W n)ᵀ).PosSemidef
    rw [hs (φ (ψ n))]
    change (W n*diagonal (x (φ (ψ n)))*(W n)ᵀ-W n*D (ψ n)*(W n)ᵀ).PosSemidef
    rw [← Matrix.sub_mul,← Matrix.mul_sub]
    exact rotated_psd (hsmall (ψ n)) (W n)
  · have hback:=value_under_rotation hZ₀ hτ huL huR D₀
    have inv : rotateStudy U Z₀=G:=by
      have hh:=undo_rotate (trL huR) G
      simpa only [Matrix.transpose_transpose,Z₀] using hh
    rw [inv] at hback
    filter_upwards [hψ.tendsto_atTop.eventually hdes,upper_near_configuration hZ₀ hτ (D ∘ ψ) hD he] with n hn hc
    let j:=φ (ψ n)
    have hrot:=value_under_rotation hG hτ (trL (hr j)) (trR (hl j)) (B j)
    have hex : (V j)ᵀ*(B j)*((V j)ᵀ)ᵀ=diagonal (x j):=by rw [hs j,undo_diag (hl j)]
    rw [hex] at hrot
    have hupp:=hn (diagonal (x j)) (Matrix.PosSemidef.diagonal (hx j))
    have htr:=hcut (x j) (hx j)
    change configurationValue G τ (B j)≤configurationValue (Z (ψ n)) τ (diagonal (x j)) at hrot
    change configurationValue Z₀ τ (diagonal (x j))≤configurationValue Z₀ τ (D (ψ n))+e at htr
    change configurationValue Z₀ τ (D (ψ n))≤configurationValue Z₀ τ D₀+e at hc
    change configurationValue Z₀ τ D₀≤configurationValue G τ C₀ at hback
    change configurationValue G τ (B j)≤configurationValue G τ C₀+ε
    dsimp only [e] at hupp htr hc
    linarith only [hrot,hupp,htr,hc,hback]

end
end ConfidenceBalls.MultiFace
