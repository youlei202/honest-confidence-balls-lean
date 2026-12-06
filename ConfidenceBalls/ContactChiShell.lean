module

public import ConfidenceBalls.ContactGaussianGamma
public import ConfidenceBalls.MultiWishartConcentration

/-! A dimension-uniform central window for a chi-square variable and a
local lower bound for its density at the central-limit scale. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian
open scoped ENNReal Topology

noncomputable section

def chiWidth := 2+2*√(varianceSum (1 : Matrix Unit Unit ℝ))

theorem chiWidth_pos : 0<chiWidth := by unfold chiWidth;positivity

theorem chiWidth_budget : varianceSum (1 : Matrix Unit Unit ℝ)/chiWidth^2≤1/2 := by
  apply (div_le_iff₀ (sq_pos_of_pos chiWidth_pos)).mpr
  unfold chiWidth
  have hh:=sq_sqrt (varianceSum_nonneg (1 : Matrix Unit Unit ℝ))
  nlinarith only [hh,sqrt_nonneg (varianceSum (1 : Matrix Unit Unit ℝ)),varianceSum_nonneg (1 : Matrix Unit Unit ℝ)]

theorem norm_central_mass (ρ : Type*) [Fintype ρ] [Nonempty ρ] :
    1/2≤(GaussianNorm.law (0 : ρ→ℝ)).real {x | |GaussianNorm.normSq x-(Fintype.card ρ:ℝ)|≤chiWidth*√(Fintype.card ρ:ℝ)} := by
  let d : ℝ:=Fintype.card ρ
  have hd : 0<d:=by dsimp [d];exact_mod_cast Fintype.card_pos
  let ε:=chiWidth/√d
  let G:=(1:Matrix Unit Unit ℝ)
  let μ:=rows ρ G
  let P : Set (ρ→Unit→ℝ):=empirical ⁻¹' (box G ε)
  have he : 0<ε:=div_pos chiWidth_pos (sqrt_pos.mpr hd)
  have hp : MeasurableSet P:=measurable_empirical (measurable_box ..)
  have hc:=box_failure (ρ:=ρ) Matrix.PosSemidef.one (T:=G) he
  change μ.real Pᶜ≤varianceSum G/(d*ε^2) at hc
  rw [measureReal_compl hp,probReal_univ] at hc
  have hs : d*ε^2=chiWidth^2:=by dsimp only [ε];rw [div_pow,sq_sqrt hd.le];field_simp
  rw [hs] at hc
  let f (z : Unit→ℝ):=z ()
  have mp : MeasurePreserving f (row G) (gaussianReal 0 1):=by
    simpa [f,G] using row_eval (T:=(1:Matrix Unit Unit ℝ)) Matrix.PosSemidef.one ()
  have m := measurePreserving_pi (fun _ : ρ=>row G) (fun _=>gaussianReal 0 1) (fun _=>mp)
  let S:={x : ρ→ℝ | |GaussianNorm.normSq x-d|≤chiWidth*√d}
  have hm : MeasurableSet S:=by unfold S GaussianNorm.normSq;exact measurableSet_le (by fun_prop) measurable_const
  have hsub : P⊆(fun z : ρ→Unit→ℝ=>fun r=>z r ()) ⁻¹' S := by
    intro z hz
    have hz' := hz () ()
    change |d⁻¹*scatter z () ()-1|≤ε at hz'
    have hmul:=mul_le_mul_of_nonneg_left hz' hd.le
    rw [←abs_of_pos hd,←abs_mul,abs_of_pos hd,mul_sub,mul_inv_cancel_left₀ hd.ne',mul_one,scatter_entry] at hmul
    change |(∑r,(z r ())^2)-d|≤chiWidth*√d
    simp_rw [←sq] at hmul
    apply hmul.trans_eq
    dsimp only [ε];rw [eq_comm,mul_div_assoc',eq_div_iff (sqrt_pos.mpr hd).ne'];nlinarith only [congrArg (fun t : ℝ=>chiWidth*t) (sq_sqrt hd.le)]
  calc
    (1:ℝ)/2≤μ.real P:=by linarith only [hc,chiWidth_budget]
    _≤_:=measureReal_mono hsub
    _=(GaussianNorm.law (0:ρ→ℝ)).real S:=by
      change ((Measure.pi (fun _ : ρ=>row G)) _).toReal=(((Measure.pi fun _ : ρ=>gaussianReal 0 1) S)).toReal
      congr 1;rw [←m.map_eq,Measure.map_apply m.measurable hm]

theorem chi_central_mass {d : ℕ} (hd : 0<d) :
    1/2≤(gammaMeasure ((d:ℝ)/2) (1/2)).real {x | |x-(d:ℝ)|≤chiWidth*√(d:ℝ)} := by
  let _ : NeZero d:=⟨hd.ne'⟩
  have hh:=gaussian_squares_law (Fin d) (q:=1) zero_lt_one
  simp only [one_mul,mul_one,Fintype.card_fin] at hh
  have hm : MeasurableSet {x : ℝ | |x-(d:ℝ)|≤chiWidth*√(d:ℝ)}:=measurableSet_le (by fun_prop) measurable_const
  rw [←hh,measureReal_def,Measure.map_apply (by unfold GaussianNorm.normSq;fun_prop) hm]
  simpa only [Set.preimage_ofPred_eq,Fintype.card_fin,measureReal_def] using norm_central_mass (Fin d)

end
end ConfidenceBalls.Contact
