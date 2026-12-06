module

public import ConfidenceBalls.MultiGaussianFaceUpper

/-! The auxiliary diagonal bound used to select measurable weights does
not change the paper's optimization over the entire union of explanations. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Matrix Topology MatrixOrder

noncomputable section

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

theorem trace_marginal {G V : Matrix ι ι ℝ} (hG : G.PosDef) (hV : V.PosSemidef)
    (f : κ→ι) (hf : Function.Injective f) :
    ((G.submatrix f f)⁻¹*V.submatrix f f).trace≤(G⁻¹*V).trace := by
  let Y:=CFC.sqrt V
  have hsym : Y.IsSymm := (CFC.sqrt_nonneg V).isSelfAdjoint.isHermitian.isSymm
  have he : Yᵀ*Y=V := by rw [hsym.eq];exact CFC.sqrt_mul_sqrt_self V hV.nonneg
  let X (r i : ι) := Y r i
  have hv : V=scatter X := by rw [← he,scatter_matrix];rfl
  have hsub : V.submatrix f f=scatter (columns f X) := by rw [← he,scatter_matrix];rfl
  rw [hsub,hv,trace_scatter,trace_scatter]
  exact Finset.sum_le_sum (fun r _=>mahalanobis_marginal hG f hf (Y r))

theorem reliable_marginal {G S : Matrix ι ι ℝ} (hG : G.PosDef) (f : κ→ι) (hf : Function.Injective f)
    (g : ν→κ) (hg : Function.Injective g) {v c : ℝ} (hv : 0<v) (h : jointAccept f G v c S) :
    jointAccept id (G.submatrix (f ∘ g) (f ∘ g)) v c (S.submatrix (f ∘ g) (f ∘ g)) := by
  let k:=f ∘ g
  obtain ⟨T,ht,hs,hc⟩:=h
  refine ⟨T.submatrix k k,ht.submatrix (hf.comp hg),hs.submatrix k,?_⟩
  have he:=trace_marginal (hG.submatrix hf) (hs.submatrix f) g hg
  exact (add_le_add (cost_marginal hG ht k (hf.comp hg) hv) (div_le_div_of_nonneg_right he (by norm_num))).trans hc

def unionFiber (G : Full ι) (F : Finset (Finset ι)) (τ : ℝ) (H : Matrix ι ι ℝ) : Set (Fiber.Point ι) :=
  {P | ∃ A∈F, ∃ S : Full ι, jointAccept (incl A) G τ 1 S ∧ diag S=H ∧ pt S=P}

theorem fiber_eq_union {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) {τ cut cap : ℝ} (hτ : 0<τ)
    (hcap : safeCut τ (G none none) cap) (H : Matrix ι ι ℝ) (hdiag : ∀j,H j j≤cut) :
    fiber G F τ (max cap cut) H=unionFiber G F τ H := by
  ext P
  constructor
  · rintro ⟨A,hA,S,_,hs,hd,hp⟩
    exact ⟨A,hA,S,hs,hd,hp⟩
  · rintro ⟨A,hA,S,hs,hd,hp⟩
    have hu:=reliable_marginal hG (incl A) (incl_injective A) (fun _ : Unit=>none)
      (fun _ _ _=>Subsingleton.elim ..) hτ hs
    have ha:=scalar_le_cut hτ (s := S none none) (hG.diag_pos (i := none)) hcap hu
    refine ⟨A,hA,S,?_,hs,hd,hp⟩
    rintro (_|j)
    · exact ha.trans (le_max_left ..)
    · have he : S (some j) (some j)=H j j := congrArg (fun Z : Matrix ι ι ℝ=>Z j j) hd
      exact he.trans_le ((hdiag j).trans (le_max_right ..))

/-- The normalized squared-radius objective in anchor and difference
coordinates, with no bound on the anchor, cross-correlations or bias. -/
def sharp (G : Full ι) (F : Finset (Finset ι)) (J : Finset ι) (τ cut : ℝ) :=
  sSup {z : ℝ | z=0 ∨ ∃ (I : Finset ι) (H : Matrix I I ℝ), admissible G I J τ cut H ∧
    z∈Fiber.value H '' convexHull ℝ (unionFiber (design G I) (localFaces F I) τ H)}

omit [Fintype ι] in
theorem frontier_eq_sharp {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (J : Finset ι)
    {τ cut cap : ℝ} (hτ : 0<τ) (hcap : safeCut τ (G none none) cap) :
    frontier G F J τ cut (max cap cut)=sharp G F J τ cut := by
  unfold frontier sharp
  apply congrArg sSup
  ext z
  have eqF (I : Finset ι) (H : Matrix I I ℝ) (h : admissible G I J τ cut H) :
      fiber (design G I) (localFaces F I) τ (max cap cut) H=unionFiber (design G I) (localFaces F I) τ H :=
    fiber_eq_union (hG.submatrix (incl_injective I)) _ hτ hcap H h.2.1
  constructor
  · rintro (rfl|⟨I,H,ha,hv⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨I,H,ha,eqF I H ha ▸ hv⟩
  · rintro (rfl|⟨I,H,ha,hv⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨I,H,ha,(eqF I H ha).symm ▸ hv⟩

end
end ConfidenceBalls.MultiFace
