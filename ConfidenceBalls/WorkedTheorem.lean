module

public import ConfidenceBalls.WorkedUnionLimit
public import ConfidenceBalls.ContactJumpOpen

/-! **Theorem 3.** The worked correlated study design has a single
interval of worst lengths, distinct identification jumps and a strictly
increasing revealed branch on each label. The common curve is continuous
through the smaller contact. Both individual jumps and the larger common
jump persist on an open set of study covariance matrices. -/

@[expose] public section

namespace ConfidenceBalls.Worked

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection MultiFace Contact
open scoped ENNReal Topology

noncomputable section

/-- All statements concern the normalized squared radius. The two
convergence assertions use the original Gaussian experiments, with the
joint minimax loss and full honesty on both labels. -/
theorem paper_shape (d : ℕ→ℕ) (N L : ℕ→ℝ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 1)) (hN : ∀n,0<N n)
    (hd : ∃D : ℝ,∀ᶠ n in atTop, |(d n:ℝ)-L n|≤D) :
    (∀f : Bool,∀c≥0,Tendsto (fun n=>rawSquared (d n) (N n) (L n) study (Diagnostic.coord f) (Diagnostic.coord (!f)) (c^2)) atTop (𝓝 (curve f c))) ∧
    (∀c≥0,Tendsto (fun n=>unionSquared (d n) (N n) (L n) c) atTop (𝓝 (common c))) ∧
    Peak.Upper.freePeak∈Ioc (2.153172433:ℝ) 2.153209613 ∧
    (∃a b e g : ℝ,maximizers (curve true)=Icc a b ∧ maximizers (curve false)=Icc e g ∧ maximizers common=Icc e b ∧
      a∈Icc 2.4516 2.4816 ∧ b∈Icc 2.9830 3.0002 ∧ e∈Icc 2.2247 2.2513 ∧ g∈Icc 2.8092 2.8235 ∧
      e<a ∧ a<g ∧ g<Diagnostic.contact false ∧ Diagnostic.contact false<b ∧ b<Diagnostic.contact true) ∧
    (∀f : Bool,MonotoneOn (curve f) (Icc 0 (Peak.Upper.centralLength f)) ∧
      AntitoneOn (curve f) (Ico (Peak.Upper.centralLength f) (Diagnostic.contact f)) ∧
      DownwardJump (curve f) (Diagnostic.contact f) ∧ ContinuousWithinAt (curve f) (Ici (Diagnostic.contact f)) (Diagnostic.contact f) ∧
      StrictMonoOn (curve f) (Ici (Diagnostic.contact f)) ∧
      (∀c≥0,c≠Diagnostic.contact f→ContinuousWithinAt (curve f) (Ici 0) c) ∧
      ∀x : ℕ→ℝ,Tendsto x atTop atTop→Tendsto (fun n=>curve f (x n)) atTop
        (𝓝 (Radial.upperRadius 1 0 1*Gram.value (design study (freeFace (Diagnostic.coord f)))))) ∧
    (DownwardJump common (Diagnostic.contact true) ∧ ContinuousWithinAt common (Ici (Diagnostic.contact true)) (Diagnostic.contact true) ∧
      ∀c≥0,c≠Diagnostic.contact true→ContinuousWithinAt common (Ici 0) c) ∧
    (∃U : Set (Full (Fin 2)), IsOpen U ∧ study∈U ∧ ∀Γ∈U, Γ.PosDef →
      identification Γ false < identification Γ true ∧ (∀f,DownwardJump (perturbedCurve Γ f) (identification Γ f)) ∧
      DownwardJump (fun c=>max (perturbedCurve Γ true c) (perturbedCurve Γ false c)) (identification Γ true)) := by
  refine ⟨fun f _ hc=>fixed_limit d N L hL hv hN hd f hc,fun _ hc=>union_normalized_limit d N L hL hv hN hd hc,
    common_height,common_plateau,?_,⟨⟨_,common_jump,common_left⟩,common_right,fun _=>common_regular⟩,open_jumps⟩
  intro f
  obtain ⟨hm,ha,hs⟩:=curve_phases f
  exact ⟨hm,ha,⟨_,jump f,curve_left f⟩,curve_right f,hs,fun _=>curve_regular f,fun _=>curve_tends_to_pair f⟩

end
end ConfidenceBalls.Worked
