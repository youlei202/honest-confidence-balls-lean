module

public import ConfidenceBalls.GaussianLabelCurve

/-! The exact two-sided statistical limit for every finite bias strictly
below or above contact, and for every finite bias with a revealed label. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

def labelSquared (d : ℕ) (L : ℝ) (G : Full (Fin 2)) (F : Finset (Finset (Fin 2))) (i : Fin 2) (b : ℝ) :=
  (labelRadius d L G F (freeFace i) (spike b (registry i))).toReal^2/L

abbrev FactorIndex:=Fin (Fintype.card (Option (Fin 2)))

theorem limit_known_label (d : ℕ→ℕ) (L b : ℕ→ℝ) {τ B : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i : Fin 2) (hn : ∀n,0≤b n) (hb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n=>labelSquared (d n) (L n) G {freeFace i} i (b n)) atTop (𝓝 (oneProgram G τ B i)) := by
  have hB : 0≤B:=le_of_tendsto_of_tendsto' tendsto_const_nhds hb hn
  have hs : Tendsto (fun n=>spike (b n) (registry i)) atTop (𝓝 (spike B (registry i))):=hb.smul_const _
  have hh:=label_radius_limit d L hτ hL hv hG {freeFace i} (freeFace i) (Finset.mem_singleton_self _) _
    (fun n=>spike_psd (hn n) _) hs (fun n=>spike_clean i (b n)) (one_interior (0:FactorIndex) hG hτ hB i)
  have he : labelValue FactorIndex G {freeFace i} (freeFace i) τ (spike B (registry i))=oneProgram G τ B i:=
    congrArg sSup (one_values (0:FactorIndex) hG hτ hB i)
  rwa [he] at hh

theorem paper_label_off_contact (d : ℕ→ℕ) (L b : ℕ→ℝ) {τ B : ℝ} (hτ : 0<τ) (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 τ)) {G : Full (Fin 2)} (hG : G.PosDef)
    (i j : Fin 2) (hij : i≠j) (hn : ∀n,0≤b n) (hb : Tendsto b atTop (𝓝 B)) (hoff : B≠squaredContact τ (MultiFace.diag G) i j) :
    Tendsto (fun n=>labelSquared (d n) (L n) G (twoFaces i j) i (b n)) atTop
      (𝓝 (if B<squaredContact τ (MultiFace.diag G) i j then max (oneProgram G τ B i) (mixedProgram G τ B i j)
        else oneProgram G τ B i)) := by
  have hB : 0≤B:=le_of_tendsto_of_tendsto' tendsto_const_nhds hb hn
  have hs : Tendsto (fun n=>spike (b n) (registry i)) atTop (𝓝 (spike B (registry i))):=hb.smul_const _
  let f:=twoFaces i j
  have hA : freeFace i∈f:=Finset.mem_insert_self ..
  have base (hin : localInterior FactorIndex G f (freeFace i) τ (spike B (registry i))) :=
    label_radius_limit d L hτ hL hv hG f (freeFace i) hA _ (fun n=>spike_psd (hn n) _) hs
      (fun n=>spike_clean i (b n)) hin
  rcases hoff.lt_or_gt with lo|hi
  · rw [ite_eq_left lo]
    have hh:=base (below_interior (0:FactorIndex) hG hτ hB i j hij lo)
    exact (two_value_formula (0:FactorIndex) hG hτ hB i j) ▸ hh
  · rw [ite_eq_right hi.not_gt]
    have hh:=base (above_interior (0:FactorIndex) hG hτ hB i j hij hi)
    have he : labelValue FactorIndex G (twoFaces i j) (freeFace i) τ (spike B (registry i))=oneProgram G τ B i:=(above_value (0:FactorIndex) hG hτ hB i j hij hi).trans (congrArg sSup (one_values (0:FactorIndex) hG hτ hB i))
    exact he ▸ hh

end
end ConfidenceBalls.Contact
