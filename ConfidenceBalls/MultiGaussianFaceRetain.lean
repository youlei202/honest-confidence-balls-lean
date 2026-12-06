module

public import ConfidenceBalls.MultiGaussianFaceValue

/-! The retained set is computed from the diagnostic Gram. On the common
Gaussian event every true reliable study stays, the actual latent Gram
lies in the selected fiber, and the nominal diagnostic constraint holds. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Matrix Topology

noncomputable section

variable {ι κ ν σ η : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype σ] [Fintype η]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] [DecidableEq σ] [DecidableEq η]

def proxy (G : Matrix ι ι ℝ) (τ v p : ℝ) (S : Matrix ι ι ℝ) :=
  p • S+(τ-p*v) • G

def retain (cut : ℝ) (H : Matrix ι ι ℝ) : Finset ι := Finset.univ.filter (fun j=>H j j≤cut)

omit [DecidableEq ι] in
@[simp] theorem mem_retain {cut : ℝ} {H : Matrix ι ι ℝ} {j : ι} : j∈retain cut H ↔ H j j≤cut := by
  simp [retain]

omit [DecidableEq σ] [DecidableEq η] in
theorem true_project {G S : Matrix ι ι ℝ} (hG : G.PosDef) (M : σ→ι→ℝ) (L : ℝ)
    {v τ p Q : ℝ} (hv : 0<v) (hτ : 0<τ) (hp : 0<p) (hvt : p*v≤τ) (hQ : p*Q≤1)
    (h : orbitAccept η G v Q S (scaledGram L M)) (f : κ→ι) (hf : Function.Injective f)
    (g : ν→κ) (hg : Function.Injective g) (hz : ∀r j,M r (f (g j))=0) :
    jointAccept g (G.submatrix f f) τ 1 ((proxy G τ v p S).submatrix f f) := by
  have ho:=orbit_marginal hG f hf hv h
  have hm (j : ν) : ((scaledGram L M).submatrix f f) (g j) (g j)=0 := by
    change L⁻¹*scatter M (f (g j)) (f (g j))=0
    simp [scatter_entry,hz]
  exact joint_transfer (hG.submatrix hf) g hv hτ hp hvt hQ (joint_of_orbit (hG.submatrix hf) g hg hm ho)

omit [DecidableEq σ] [DecidableEq η] in
theorem true_scalar {G S : Matrix ι ι ℝ} (hG : G.PosDef) (M : σ→ι→ℝ) (L : ℝ)
    {v τ p Q cap : ℝ} (hv : 0<v) (hτ : 0<τ) (hp : 0<p) (hvt : p*v≤τ) (hQ : p*Q≤1)
    (h : orbitAccept η G v Q S (scaledGram L M)) (j : ι) (hz : ∀r,M r j=0)
    (hc : safeCut τ (G j j) cap) : proxy G τ v p S j j≤cap := by
  have hpos : 0<G j j := hG.diag_pos
  exact scalar_le_cut hτ hpos hc (true_project hG M L hv hτ hp hvt hQ h (fun _ : Unit=>j)
    (fun _ _ _=>Subsingleton.elim ..) id Function.injective_id (fun r _=>hz r))

omit [DecidableEq σ] [DecidableEq η] in
theorem selected_state {G S : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (A J : Finset ι)
    (hA : A∈F) (hAJ : A⊆J) (M : σ→Option ι→ℝ) (L : ℝ)
    (hz : ∀r,M r none=0) (hJ : ∀ r j,j∈J→M r (some j)=0)
    {v τ p Q cut anchorCap : ℝ} (hv : 0<v) (hτ : 0<τ) (hp : 0<p) (hvt : p*v≤τ) (hQ : p*Q≤1)
    (hsafe : ∀j,safeCut τ (G (some j) (some j)) cut) (hanchor : safeCut τ (G none none) anchorCap)
    (h : orbitAccept η G v Q S (scaledGram L M)) :
    let Z:=proxy G τ v p S
    let I:=retain cut (diag Z)
    let H:=diag (design Z I)
    pt (design Z I)∈fiber (design G I) (localFaces F I) τ (max anchorCap cut) H ∧ admissible G I J τ cut H := by
  dsimp only
  let Z:=proxy G τ v p S
  let I:=retain cut (diag Z)
  have hJI : J⊆I := fun j hj=>mem_retain.mpr (true_scalar hG M L hv hτ hp hvt hQ h (some j) (fun r=>hJ r j hj) (hsafe j))
  have hdiag (j : I) : (diag Z) j j≤cut := mem_retain.mp j.property
  have ha0:=true_scalar hG M L hv hτ hp hvt hQ h none hz hanchor
  have hf (r : σ) (j : Option (localFace I A)) : M r (incl I (incl (localFace I A) j))=0 := by
    rcases j with _|j
    · exact hz r
    · exact hJ r j.val.val (hAJ (by simpa [localFace] using j.property))
  have hjoint:=true_project hG M L hv hτ hp hvt hQ h (incl I) (incl_injective _) (incl (localFace I A)) (incl_injective _) hf
  have hd0 (r : σ) (j : localFace I J) : M r (some (j.val.val))=0 :=
    hJ r _ (by simpa [localFace] using j.property)
  have hnom:=true_project hG M L hv hτ hp hvt hQ h (fun j : I=>some j.val)
    ((Option.some_injective _).comp Subtype.val_injective) (fun j : localFace I J=>j.val) Subtype.val_injective hd0
  refine ⟨⟨localFace I A,mem_localFaces hA (hAJ.trans hJI),design Z I,?_,hjoint,rfl,rfl⟩,hJI,hdiag,hnom⟩
  rintro (_|j)
  · exact ha0.trans (le_max_left ..)
  · exact (hdiag j).trans (le_max_right ..)

end
end ConfidenceBalls.MultiFace
