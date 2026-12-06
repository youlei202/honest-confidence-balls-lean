module

public import ConfidenceBalls.GaussianFaceClosedLower
public import ConfidenceBalls.MultiGaussianFaceSharp

/-! The complete face-program lower bound for feasible radius sequences.
Every point in the convex hull has a finite set of competing labels.
Every retained subset is tested through an exact Gaussian simulator. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem feasible_sharp_lower (d : ℕ→ℕ) [∀n,NeZero (d n)] (L : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ)
    (hL : Tendsto L atTop atTop) (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ))
    {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (J : Finset ι) (hJ : ∃A∈F,A⊆J)
    (r : ℕ→ℝ) (hr : ∀n,0≤r n)
    (hfeas : ∀n, Experiment.feasible (model (σ := Fin (d n)) G) Prod.fst (coverage F) (nominal J)
      (ENNReal.ofReal (r n)) (SingleLower.ee (-L n))) {c : ℝ} (hc0 : 0≤c) (hc : ∀ᶠ n in atTop,r n^2≤c*L n)
    (cut : ℝ) : sharp G F J τ cut≤c := by
  apply csSup_le ⟨0,Or.inl rfl⟩
  rintro z (rfl|⟨I,H,had,P,hP,rfl⟩)
  · exact hc0
  obtain ⟨hJI,_,hdiag⟩:=had
  obtain ⟨A₀,h₀,hAJ⟩:=hJ
  have hj : ∃A∈localFaces F I,A⊆localFace I J := by
    refine ⟨localFace I A₀,mem_localFaces h₀ (hAJ.trans hJI),?_⟩
    intro i hi
    simpa only [localFace,Finset.mem_filter,Finset.mem_univ,true_and] using
      hAJ (by simpa only [localFace,Finset.mem_filter,Finset.mem_univ,true_and] using hi)
  obtain ⟨γ,hγ,w,Z,hw,h1,hZ,hp⟩ := mem_convexHull_iff_exists_fintype.mp hP
  let _ := hγ
  choose Aj hAj S hS he hPt using hZ
  have hg : (design G I).PosDef := hG.submatrix (incl_injective I)
  have hh:=closed_faces_lower d L hτ hL hv hg (localFaces F I) (localFace I J) hj r hr
    (fun n=>discard_feasible hG F I J hJI (hfeas n)) H hdiag S Aj hAj hS he w hw h1 hc
  rw [← hp]
  simpa only [hPt] using hh

end
end ConfidenceBalls.MultiFace
