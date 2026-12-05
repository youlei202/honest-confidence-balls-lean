module

public import ConfidenceBalls.LowerAsymptotic

/-! When two allowed reliability sets are disjoint, opposite displacements
in any direction of the noise ellipsoid can be hidden from the auxiliary
studies. The enclosing radius on that nominal face equals the trusted
projection's full operator norm. -/

@[expose] public section

namespace ConfidenceBalls.AnchoredFaces

open Set
open ConfidenceBalls.LowDesign

noncomputable section

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Stack (κ E : Type*) := E × (κ → E)

def anchor : Stack κ E →L[ℝ] E := ContinuousLinearMap.fst ℝ E (κ → E)

def face (I : Finset κ) : Set (Stack κ E) := {m | ∀ i ∈ I, m.2 i = m.1}

def allowed (q : ℕ) : Set (Stack κ E) := {m | ∃ I : Finset κ, q ≤ I.card ∧ m ∈ face I}

omit [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem face_subset {I : Finset κ} {q : ℕ} (h : q ≤ I.card) :
    face (E := E) I ⊆ allowed q := fun _ hI => ⟨I,h,hI⟩

omit [Fintype κ] [NormedSpace ℝ E] in
theorem face_closed (I : Finset κ) : IsClosed (face (E := E) I) := by
  have he : face (E := E) I = ⋂ i : I, {m : Stack κ E | m.2 i = m.1} := by
    ext x
    simp [face]
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_fst

omit [NormedSpace ℝ E] in
theorem allowed_closed (q : ℕ) : IsClosed (allowed (κ := κ) (E := E) q) := by
  classical
  have he : allowed (κ := κ) (E := E) q = ⋃ I : {I : Finset κ // q ≤ I.card}, face I.val := by
    ext m
    simp [allowed]
  rw [he]
  exact isClosed_iUnion_of_finite fun I => face_closed I.val

theorem face_homogeneous (I : Finset κ) : homogeneous (face (E := E) I) := by
  intro s _ m hm i hi
  change s • m.2 i = s • m.1
  rw [hm i hi]

theorem allowed_homogeneous (q : ℕ) : homogeneous (allowed (κ := κ) (E := E) q) := by
  rintro s hs m ⟨I,hI,hm⟩
  exact ⟨I,hI,face_homogeneous I s hs m hm⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The factor can mix all studies and coordinates and may have a kernel. -/
theorem disjoint_radius (A : G →L[ℝ] Stack κ E) (M : Set (Stack κ E)) (I J : Finset κ)
    (hIJ : Disjoint I J) (hI : face I ⊆ M) (hJ : face J ⊆ M) :
    designRadius A anchor M (face I) 1 = ‖anchor.comp A‖ := by
  classical
  have hu : ‖anchor.comp A‖ ∈ caps A anchor M (face I) 1 := by
    simpa using anchor_cap A anchor M (face I) (show (0:ℝ) ≤ 1 by norm_num)
  have hb : BddBelow (caps A anchor M (face I) 1) := ⟨0,fun _ h => h.1⟩
  apply le_antisymm (csInf_le hb hu)
  apply le_csInf ⟨_,hu⟩
  intro r hr
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hr.1
  intro g hg
  let d := A g
  let z : Stack κ E := (0, fun j => if j ∈ I then d.2 j-d.1 else d.1-d.2 j)
  have hlo : z-d ∈ face I := by
    intro i hi
    simp [z,hi]
  have hhi : z+d ∈ face J := by
    intro j hj
    have hj' : j ∉ I := fun hi => Finset.disjoint_left.mp hIJ hi hj
    simp [z,hj']
  have hfit : compatible A 1 z (z-d) := ⟨g,hg.le,sub_add_cancel _ _⟩
  have hfit' : compatible A 1 z (z+d) := by
    refine ⟨-g,by simpa only [norm_neg] using hg.le,?_⟩
    rw [map_neg]
    change z+d+-d=z
    abel
  obtain ⟨c,hc⟩ := hr.2 z ⟨z-d,hlo,hfit⟩
  have h₁ := hc (z-d) (hI hlo) hfit
  have h₂ := hc (z+d) (hJ hhi) hfit'
  have he := (dist_triangle (anchor (z-d)) c (anchor (z+d))).trans (add_le_add
    ((dist_comm _ _).trans_le h₁) h₂)
  have hd : dist (anchor (z-d)) (anchor (z+d)) = 2*‖d.1‖ := by
    change dist (0-d.1) (0+d.1) = _
    rw [dist_eq_norm,zero_sub,zero_add,show -d.1-d.1= -((2:ℝ) • d.1) by rw [two_smul]; abel,
      norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  rw [hd] at he
  change ‖d.1‖ ≤ r
  linarith

/-- At least q reliable auxiliaries, with an arbitrary nominal set of exactly
q identities. The trusted radius is unavoidable even when the only noise
directions in the stacked observations are highly correlated. -/
theorem at_least_q_radius (A : G →L[ℝ] Stack κ E) {q : ℕ} (I : Finset κ)
    (hI : I.card=q) (hcount : 2*q ≤ Fintype.card κ) :
    designRadius A anchor (allowed q) (face I) 1 = ‖anchor.comp A‖ := by
  classical
  have hcard : q ≤ Iᶜ.card := by rw [Finset.card_compl,hI]; omega
  obtain ⟨J,hJI,hJ⟩ := Finset.exists_subset_card_eq hcard
  apply disjoint_radius A _ I J _ (face_subset hI.ge) (face_subset hJ.ge)
  exact Finset.disjoint_left.mpr fun _ hi hj => Finset.mem_compl.mp (hJI hj) hi

end

section Sequences

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Topology

variable (Label Noise Target : ℕ → Type*) [∀ n, Fintype (Label n)]
  [∀ n, NormedAddCommGroup (Noise n)] [∀ n, InnerProductSpace ℝ (Noise n)]
  [∀ n, MeasurableSpace (Noise n)] [∀ n, BorelSpace (Noise n)] [∀ n, FiniteDimensional ℝ (Noise n)]
  [∀ n, NormedAddCommGroup (Target n)] [∀ n, InnerProductSpace ℝ (Target n)]
  [∀ n, MeasurableSpace (Target n)] [∀ n, BorelSpace (Target n)]
  [∀ n, TopologicalSpace.SeparableSpace (Target n)]

/-- The statistical specialization allows the number of auxiliaries, the
reliability count, the covariance factor and the target dimension to vary.
It applies to every randomized procedure through the experimental radius. -/
theorem trusted_squeeze (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hrank : Tendsto (fun n => (Module.finrank ℝ (Noise n) : ℝ)/L n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∀ᶠ n in atTop, ∀ (A : Noise n →L[ℝ] Stack (Label n) (Target n)) (q : ℕ) (I : Finset (Label n)),
      I.card=q → 2*q ≤ Fintype.card (Label n) →
      let R := Experiment.radius (observationLaw A) anchor (allowed q) (face I) (ENNReal.ofReal (exp (-L n)))
      ENNReal.ofReal ((1-η)*√(2*L n)*‖anchor.comp A‖) ≤ R ∧
        R ≤ ENNReal.ofReal ((1+η)*√(2*L n)*‖anchor.comp A‖) := by
  filter_upwards [low_rank_squeeze Noise (fun n => Stack (Label n) (Target n)) Target L hL hrank hη hη']
    with n hn
  intro A q I hcard hcount
  have he := hn A anchor (allowed q) (face I) (allowed_closed q) (face_subset hcard.ge)
    (allowed_homogeneous q) (face_homogeneous I)
  simpa only [at_least_q_radius A I hcard hcount] using he

end Sequences
end ConfidenceBalls.AnchoredFaces
