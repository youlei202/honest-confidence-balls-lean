module

public import ConfidenceBalls.RawRegistryLevel

/-! An iid comparison may need a different confidence exponent for the
Gaussian reference rule. At ordinary shells its ratio to L suffices; in
the tangency layer a bounded additive change suffices. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def calibratedTarget (G : Full (Fin 2)) (d : ℕ→ℕ) (L l b : ℕ→ℝ) (τ : ℝ) (i j : Fin 2) (W : ℝ) : Prop :=
  (∃B,Tendsto b atTop (𝓝 B) ∧ W=closedCurve G τ B i j) ∨
  (boundedLevel L l ∧ contactLayer d L b τ (squaredContact τ (MultiFace.diag G) i j) ∧ W=oneProgram G τ (squaredContact τ (MultiFace.diag G) i j) i) ∨
  (Tendsto b atTop atTop ∧ W=Revealed.pairBound G τ i)

theorem calibrated_reference_ball (d : ℕ→ℕ) (N L l : ℕ→ℝ) {τ : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) (hr : Tendsto (fun n=>l n/L n) atTop (𝓝 1)) (hN : ∀n,0<N n)
    {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) (i j : Fin 2) (hij : i≠j) :
    ∃ K : (n : ℕ)→Experiment.Rule (Data (Fin (d n)) (Fin 2)) (V (d n)), (∀n,IsMarkovKernel (K n)) ∧
      (∀n,Experiment.valid (original ((N n)⁻¹•Γ)) Prod.fst (K n) (coverage (twoFaces i j)) ⊤ (SingleLower.ee (-l n))) ∧
      ∀u : Bool, let a:=LabelSelection.selected u i j; let f:=LabelSelection.selected (!u) i j
        (∀ (b : ℕ→ℝ), (∀n,0≤b n) → ∀W : ℝ, calibratedTarget (diffCov Γ) d L l b τ a f W →
          ∀ε>0, ∀ᶠ n in atTop, Experiment.valid (original ((N n)⁻¹•Γ)) Prod.fst (K n) (rawShell (d n) (N n) (L n) a (b n))
            (ENNReal.ofReal (√(L n*(W+ε)/N n))) (SingleLower.ee (-l n))) ∧
        ∀ε>0, ∀ᶠ n in atTop, ∀B≥0,Experiment.valid (original ((N n)⁻¹•Γ)) Prod.fst (K n) (rawPrefix (d n) (N n) (L n) a B)
          (ENNReal.ofReal (√(L n*(envelope (diffCov Γ) τ B a f+ε)/N n))) (SingleLower.ee (-l n)) := by
  let G:=diffCov Γ
  have hG : G.PosDef:=congruence_posDef hΓ (delta_injective (ι:=Fin 2))
  obtain ⟨hl,hd⟩:=level_limits hL hr
  let s n:=max (L n/l n) 0
  have hs : Tendsto s atTop (𝓝 1):=by simpa only [max_eq_left one_pos.le] using hd.max (tendsto_const_nhds (x:=(0:ℝ)))
  have hv' : Tendsto (fun n=>(d n:ℝ)/l n) atTop (𝓝 τ):=by
    have hh:=hv.mul hd
    rw [mul_one] at hh
    apply hh.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  obtain ⟨K,hK,hcov,hw⟩:=raw_common_ball d N l hτ hl hv' hN hΓ i j hij
  refine ⟨K,hK,hcov,?_⟩
  intro u
  let a:=LabelSelection.selected u i j
  let f:=LabelSelection.selected (!u) i j
  constructor
  · intro b hb W hreg ε hε
    let x n:=s n*b n
    have hx n : 0≤x n:=mul_nonneg (le_max_right ..) (hb n)
    have hmode : sphericalTarget G d l x τ a f W:=by
      rcases hreg with ⟨B,hb',he⟩|⟨hc,hlayer,he⟩|⟨he,hW⟩
      · exact Or.inl ⟨B,by simpa only [one_mul] using hs.mul hb',he⟩
      · exact Or.inr (Or.inl ⟨layer_change d L l b hL hl hc hlayer,he⟩)
      · exact Or.inr (Or.inr ⟨hs.pos_mul_atTop one_pos he,hW⟩)
    have hc : Tendsto (fun n=>l n/L n*(W+ε/2)) atTop (𝓝 (W+ε/2)):=by simpa only [one_mul] using hr.mul_const (W+ε/2)
    filter_upwards [(hw u).1 x hx W hmode (ε/2) (half_pos hε),hL.eventually_gt_atTop 0,hl.eventually_gt_atTop 0,
      hc.eventually (gt_mem_nhds (show W+ε/2<W+ε by linarith))] with n hn hp hj hgap
    rw [scaled_shell (d n) (hN n) hp hj]
    have hxn : x n=L n/l n*b n:=by dsimp only [x,s];rw [max_eq_left (div_nonneg hp.le hj.le)]
    rw [← hxn]
    apply Experiment.valid_mono hn subset_rfl
    apply ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (div_le_div_of_nonneg_right _ (hN n).le))
    have hh:=mul_le_mul_of_nonneg_left hgap.le hp.le
    have he : L n*(l n/L n*(W+ε/2))=l n*(W+ε/2):=by field_simp
    rwa [he] at hh
  · intro ε hε
    let T:=configurationBound G τ
    have hmix : Tendsto (fun n=>l n/L n*max 1 (L n/l n)) atTop (𝓝 1):=by
      simpa only [max_self,mul_one] using hr.mul ((tendsto_const_nhds (x:=(1:ℝ))).max hd)
    have hsmall : Tendsto (fun n=>|l n/L n*max 1 (L n/l n)-1| *|T|+(l n/L n)*(ε/4)) atTop (𝓝 (ε/4)):=by
      simpa only [sub_self,abs_zero,zero_mul,one_mul,zero_add] using (((hmix.sub_const 1).abs.mul_const |T|).add (hr.mul_const (ε/4)))
    filter_upwards [(hw u).2 (ε/4) (by linarith),hL.eventually_gt_atTop 0,hl.eventually_gt_atTop 0,
      hsmall.eventually (gt_mem_nhds (show ε/4<ε by linarith))] with n hn hp hj hgap
    intro B hB
    rw [scaled_prefix (d n) (hN n) hp hj]
    have ha : 0<L n/l n:=div_pos hp hj
    have hW:=envelope_cap hG hτ hB a f
    let W:=envelope G τ B a f
    let m:=max 1 (L n/l n)
    let r:=l n/L n
    have hprod : (r*m-1)*W≤|r*m-1| *|T|:=mul_le_mul (le_abs_self _) (hW.2.trans (le_abs_self _)) hW.1 (abs_nonneg _)
    have he : r*(m*W+ε/4)≤W+ε:=by
      change |r*m-1| *|T|+r*(ε/4)<ε at hgap
      linarith only [hprod,hgap]
    have hh:=mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (add_le_add (envelope_dilate hG hτ hB ha a f) (le_refl (ε/4))) (div_nonneg hj.le hp.le)).trans he) hp.le
    have eq (z : ℝ) : L n*(l n/L n*z)=l n*z:=by field_simp
    rw [eq] at hh
    apply Experiment.valid_mono (hn (L n/l n*B) (mul_nonneg ha.le hB)) subset_rfl
    exact ENNReal.ofReal_le_ofReal (sqrt_le_sqrt (div_le_div_of_nonneg_right hh (hN n).le))

end
end ConfidenceBalls.Raw.Registry
