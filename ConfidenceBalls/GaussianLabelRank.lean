module

public import ConfidenceBalls.ContactGaussianGeometry
public import ConfidenceBalls.GaussianLabelMinimax
public import ConfidenceBalls.GaussianLabelSlice

/-! One free diagnostic column gives exactly the rank-one noncentral
rate, without loss from the factor-row dimension or the extension to
the original three observations. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

variable {ι η γ : Type*} [Fintype ι] [Fintype η] [Fintype γ] [DecidableEq ι] [DecidableEq η] [DecidableEq γ]

def freeFace (i : Fin 2) : Finset (Fin 2):=Finset.univ.erase i

def twoFaces (i j : Fin 2) : Finset (Finset (Fin 2)):={freeFace i,freeFace j}

omit [Fintype ι] [DecidableEq ι] in
theorem spike_psd {b : ℝ} (hb : 0≤b) (e : ι→ℝ) : (spike b e).PosSemidef := by
  rw [← factorAt_gram () hb e]
  exact Studies.diagnostic_gram_psd (factorAt () b e)

theorem spike_clean (i : Fin 2) (b : ℝ) (j : Fin 2) (h : j∈freeFace i) : spike b (registry i) j j=0 := by
  have hn : j≠i:=(Finset.mem_erase.mp h).1
  simp [spike,vecMulVec_apply,registry,hn]

theorem rank_dimension (a : η) (c : γ) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (e : ι→ℝ) :
    rankRate η τ G e b H=rankRate γ τ G e b H := by
  have ⟨hk,he⟩:=positiveRoot_spec hτ hb (Gram.loss_nonneg hH.posSemidef (G⁻¹*ᵥe))
  exact (rank_support_at a hG hH hτ hb hk e he).1.trans (rank_support_at c hG hH hτ hb hk e he).1.symm

theorem rank_accept (a : η) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {τ b z : ℝ} (hτ : 0<τ) (hb : 0≤b) (e : ι→ℝ) :
    orbitAccept η G τ z H (spike b e) ↔ rankRate η τ G e b H≤z := by
  refine ⟨fun h=>csInf_le ⟨0,fun _ hg=>accepted_nonneg hτ hG hg⟩ h,?_⟩
  intro hh
  obtain ⟨T,q,hT,hd,hc⟩:=rank_realized a hG hH hτ hb e
  refine ⟨τ•T,factorAt a b q,factorAt a b e,hT.smul hτ,?_,factorAt_gram a hb e,?_⟩
  · rw [factorAt_gram a hb q,hd];rfl
  · rw [cost_scale hT hτ,factorAt_diff a hb];exact hc.le.trans hh

theorem rank_accept_canonical (a : η) (c : γ) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {τ b z : ℝ} (hτ : 0<τ) (hb : 0≤b) (e : ι→ℝ) :
    orbitAccept η G τ z H (spike b e) ↔ rankRate γ τ G e b H≤z := by
  rw [rank_accept a hG hH hτ hb e,rank_dimension a c hG hH hτ hb e]

omit [DecidableEq η] in
theorem supported_gram (i : Fin 2) (M : Matrix η (Fin 2) ℝ) (hc : ∀r j,j∈freeFace i→M r j=0) :
    Mᵀ*M=spike (∑r,(M r i)^2) (registry i) := by
  ext j k
  by_cases hj : j=i <;> by_cases hk : k=i
  · subst j;subst k;simp [Matrix.mul_apply,spike,vecMulVec_apply,registry,pow_two]
  · subst j;simp [Matrix.mul_apply,spike,vecMulVec_apply,registry,hk,fun r=>hc r k (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩)]
  · subst k;simp [Matrix.mul_apply,spike,vecMulVec_apply,registry,hj,fun r=>hc r j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)]
  · simp [Matrix.mul_apply,spike,vecMulVec_apply,registry,hj,hk,fun r=>hc r j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)]

theorem slice_projection {G : Full (Fin 2)} (hG : G.PosDef) {τ z : ℝ} (hτ : 0<τ) (i : Fin 2) {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : H.PosDef) :
    (∃S : Full (Fin 2),jointAccept (incl (freeFace i)) G τ z S ∧ MultiFace.diag S=H) ↔ freeRate (Fin 2) τ (MultiFace.diag G) (registry i) H≤z := by
  let D:=MultiFace.diag G
  have hD : D.PosDef:=hG.submatrix (Option.some_injective _)
  let e:=registry i
  have hne : e≠0:=by intro he;have hh:=congrFun he i;simp [e,registry] at hh
  constructor
  · rintro ⟨S,hS,he⟩
    obtain ⟨M,hm,hM⟩:=project_slice hG hτ (freeFace i) hS
    rw [he,supported_gram i M hm] at hM
    let b:=∑r,(M r i)^2
    have hb : 0≤b:=Finset.sum_nonneg fun _ _=>sq_nonneg _
    have hv:=(rank_accept_canonical (none : Option (Fin 2)) (0:Fin 2) hD hH hτ hb e).mp hM
    have hu:=(rank_accept (0:Fin 2) hD hH hτ hb e).mpr hv
    exact csInf_le ⟨0,fun _ ⟨_,_,hh⟩=>accepted_nonneg hτ hD hh⟩ ⟨b,hb,hu⟩
  · intro hv
    let b:=freeLength τ D H e
    have hb : 0≤b:=(freeRoot_spec hτ hD hH hne).2.1
    have hu:=(free_affine_support (0:Fin 2) hτ hD hH hne).1
    have hor:=(rank_accept (0:Fin 2) hD hH hτ hb e).mpr (hu ▸ hv)
    exact extend_slice hG hτ (freeFace i) (spike_clean i b) hor

theorem typical_rank_orbit (a : η) {G : Matrix ι ι ℝ} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (e : ι→ℝ) :
    orbitAccept η G τ 0 (spike b e+τ•G) (spike b e) := by
  refine ⟨τ•G,factorAt a b e,factorAt a b e,hG.smul hτ,?_,factorAt_gram a hb e,?_⟩
  · rw [factorAt_gram a hb e]
  · rw [cost_scale hG hτ,divergence_self hG,factorAt_diff a hb];simp [Gram.loss]

end
end ConfidenceBalls.Contact
