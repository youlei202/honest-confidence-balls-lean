module

public import ConfidenceBalls.WorkedFace
public import ConfidenceBalls.ContactJumpRate
public import ConfidenceBalls.ContactMonotoneContinuous

/-! Equality between the two-face statistical optimization and the
certified real optimization for the example, for both possible labels and
every nonnegative squared bias. -/

@[expose] public section

namespace ConfidenceBalls.Worked

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection MultiFace Contact

noncomputable section

private def ordered (f : Bool) (accept : Peak.M2→Prop) : Set ℝ:=
  {z | ∃(S V : Peak.M3) (a : ℝ),Peak.Upper.closedFace f S ∧ Peak.Upper.closedFace (!f) V ∧
    Peak.diagnostic S=Peak.diagnostic V ∧ accept (Peak.diagnostic S) ∧ a∈Icc (0:ℝ) 1 ∧
    z=Fiber.value (Peak.diagnostic S) (a•Peak.anchor S+(1-a)•Peak.anchor V)}

private theorem exchange (f : Bool) (accept : Peak.M2→Prop) : ordered f accept=ordered (!f) accept := by
  suffices h : ∀j,ordered j accept⊆ordered (!j) accept from
    Set.Subset.antisymm (h f) (by simpa only [Bool.not_not] using h (!f))
  rintro j z ⟨S,V,a,hs,hv,hd,hA,ha,rfl⟩
  refine ⟨V,S,1-a,hv,by simpa only [Bool.not_not] using hs,hd.symm,hd ▸ hA,⟨by linarith [ha.2],by linarith [ha.1]⟩,?_⟩
  rw [← hd,show 1-(1-a)=a by ring,add_comm]

private theorem ordered_eq (f : Bool) (A : Peak.M2→Prop) : ordered f A=Peak.Upper.mixedValues A := by
  cases f
  · exact exchange false A
  · rfl

private theorem rate {S : Peak.M3} (hS : S.PosDef) (f : Bool) {B : ℝ} (hb : 0≤B) :
    rankRate (Fin 2) 1 (MultiFace.diag noise) (registry (Diagnostic.coord f)) B (Peak.diagnostic S)=
      Peak.nominalCost (Peak.diagnostic S) (Diagnostic.coord f) B := by
  have he : MultiFace.diag noise=Peak.C:=numbered_diag _
  rw [he]
  exact Diagnostic.matrix_rate (0:Fin 2) (hS.submatrix (Fin.succ_injective 2)) f hb

theorem mixed_sets (f : Bool) {B : ℝ} (hb : 0≤B) :
    Contact.mixedValues noise 1 B (Diagnostic.coord f) (Diagnostic.coord (!f))=
      Peak.Upper.mixedValues (fun H=>Peak.nominalCost H (Diagnostic.coord f) B≤1) := by
  rw [← ordered_eq f]
  ext z
  constructor
  · rintro ⟨H,S,V,a,hN,hS,hV,hD,hE,ha,hb',hv⟩
    let s:=unnumbered S
    let v:=unnumbered V
    have hs : numbered s=S:=numbered_surj S
    have hw : numbered v=V:=numbered_surj V
    have h₁:=(numbered_face f s).mp (hs.symm ▸ hS)
    have h₂:=(numbered_face (!f) v).mp (hw.symm ▸ hV)
    have p₁:=Peak.Upper.closedFacePositive h₁
    have p₂:=Peak.Upper.closedFacePositive h₂
    have d₁ : Peak.diagnostic s=H:=(numbered_diag s).symm.trans ((congrArg MultiFace.diag hs).trans hD)
    have d₂ : Peak.diagnostic v=H:=(numbered_diag v).symm.trans ((congrArg MultiFace.diag hw).trans hE)
    refine ⟨s,v,a,h₁,h₂,d₁.trans d₂.symm,?_,⟨ha,hb'⟩,?_⟩
    · change Peak.nominalCost (Peak.diagnostic s) (Diagnostic.coord f) B≤1
      rw [← rate p₁ f hb,d₁];exact hN
    · rw [← numbered_point p₁.isHermitian.isSymm,← numbered_point p₂.isHermitian.isSymm,hs,hw,d₁];exact hv.symm
  · rintro ⟨S,V,a,hS,hV,hd,hN,ha,hz⟩
    have p₁:=Peak.Upper.closedFacePositive hS
    have p₂:=Peak.Upper.closedFacePositive hV
    refine ⟨Peak.diagnostic S,numbered S,numbered V,a,?_,(numbered_face f S).mpr hS,
      (numbered_face (!f) V).mpr hV,numbered_diag S,(numbered_diag V).trans hd.symm,ha.1,ha.2,?_⟩
    · rw [rate p₁ f hb];exact hN
    · rw [numbered_point p₁.isHermitian.isSymm,numbered_point p₂.isHermitian.isSymm];exact hz.symm

theorem mixed_value (f : Bool) {B : ℝ} (hb : 0≤B) :
    mixedProgram noise 1 B (Diagnostic.coord f) (Diagnostic.coord (!f))=Peak.Upper.shellValue f B := by
  rw [mixedProgram,mixed_sets f hb]
  let A (H : Peak.M2):=Peak.nominalCost H (Diagnostic.coord f) B≤1
  let W:=Peak.Upper.mixedValues A
  change sSup (insert 0 W)=sSup W
  by_cases hn : W.Nonempty
  · obtain ⟨z,hz⟩:=hn
    have hzn : 0≤z:=by
      obtain ⟨S,V,a,hs,hv,hd,_,ha,rfl⟩:=hz
      exact Peak.Upper.pair_nonneg hs hv hd ha
    exact (csSup_insert (Peak.Upper.mixed_bounded A) ⟨z,hz⟩).trans
      (sup_eq_right.mpr (hzn.trans (le_csSup (Peak.Upper.mixed_bounded A) hz)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hn];simp

end
end ConfidenceBalls.Worked
