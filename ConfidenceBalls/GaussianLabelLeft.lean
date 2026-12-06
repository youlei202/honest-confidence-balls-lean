module

public import ConfidenceBalls.GaussianLabelLimit

/-! Scaling all candidate Grams toward the central typical Gram gives a
one-sided bound on the entire convexified payoff. Compactness gives the
opposite inequality, including at the first touching of the label sets. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι]

theorem label_radial_scale {G : Full ι} (hG : G.PosDef) (F : Finset (Finset ι)) (A : Finset ι)
    {τ a : ℝ} (hτ : 0<τ) (ha : 0<a) (ha' : a≤1) (B : Matrix ι ι ℝ) :
    a*labelValue η G F A τ B≤labelValue η G F A τ (a•B) := by
  classical
  let V:=labelValue η G F A τ (a•B)
  have hc : a*τ≤τ:=mul_le_of_le_one_left hτ.le ha'
  have hb : 0≤τ-a*τ:=sub_nonneg.mpr hc
  have hQ : a*1≤1:=by simpa only [mul_one] using ha'
  have hD : (diag G).PosDef:=hG.submatrix (Option.some_injective _)
  have hbound : labelValue η G F A τ B≤V/a := by
    apply csSup_le (insert_nonempty _ _)
    intro z hz
    rcases mem_insert_iff.mp hz with rfl|⟨H,hn,⟨_,A',hA',S₀,hs₀,he₀,_⟩,P,hP,rfl⟩
    · exact div_nonneg (label_nonneg hG F A hτ _) ha.le
    let H':=proxy (diag G) τ τ a H
    let T (S : Full ι):=proxy G τ τ a S
    have diagT (S : Full ι) (hS : diag S=H) : diag (T S)=H':=by
      change a•diag S+(τ-a*τ)•diag G=a•H+(τ-a*τ)•diag G
      rw [hS]
    have hn':=label_orbit_transfer hD hτ hτ ha hc hQ hn
    have hh₀ : (unionFiber G {A} τ H').Nonempty:=⟨_,A',hA',T S₀,joint_transfer hG _ hτ hτ ha hc hQ hs₀,diagT S₀ he₀,rfl⟩
    obtain ⟨γ,hγ,w,Z,hw,h1,hZ,hp⟩:=mem_convexHull_iff_exists_fintype.mp hP
    let _:=hγ
    choose Aj hAj S hS he hPt using hZ
    let P':=∑j,w j•pt (T (S j))
    have hP' : P'∈convexHull ℝ (unionFiber G F τ H'):=by
      apply mem_convexHull_iff_exists_fintype.mpr
      exact ⟨γ,hγ,w,fun j=>pt (T (S j)),hw,h1,fun j=>⟨Aj j,hAj j,T (S j),joint_transfer hG _ hτ hτ ha hc hQ (hS j),diagT _ (he j),rfl⟩,rfl⟩
    have hh : Fiber.value H' P'≤V:=le_csSup ⟨_,label_values_bound hG F A hτ _⟩ (mem_insert_of_mem _ ⟨H',hn',hh₀,P',hP',rfl⟩)
    have hmix:=mixture_value_lower (nominal_posdef hn) hD S (fun _=>G) (fun _=>hG.posSemidef) (fun _=>rfl) w hw h1 ha hb
    have hl : a*Fiber.value H P≤Fiber.value H' P':=by
      rw [← hp];simpa only [hPt,T,proxy,H',P'] using hmix
    exact (le_div_iff₀ ha).mpr ((mul_comm (Fiber.value H P) a) ▸ hl.trans hh)
  linarith only [(le_div_iff₀ ha).mp hbound]

end
end ConfidenceBalls.MultiFace

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace
open scoped ENNReal Topology

noncomputable section

theorem closed_left_limit {G : Full (Fin 2)} (hG : G.PosDef) {τ B : ℝ} (hτ : 0<τ) (hB : 0<B)
    (F : Finset (Finset (Fin 2))) (i : Fin 2) (b : ℕ→ℝ) (hb : Tendsto b atTop (𝓝 B)) (hleft : ∀ᶠ n in atTop,b n≤B) :
    Tendsto (fun n=>labelValue FactorIndex G F (freeFace i) τ (spike (b n) (registry i))) atTop
      (𝓝 (labelValue FactorIndex G F (freeFace i) τ (spike B (registry i)))) := by
  let W (b : ℝ):=labelValue FactorIndex G F (freeFace i) τ (spike b (registry i))
  have hs : Tendsto (fun n=>spike (b n) (registry i)) atTop (𝓝 (spike B (registry i))):=hb.smul_const _
  have ht : Tendsto (fun n=>b n/B*W B) atTop (𝓝 (W B)):=by
    simpa only [div_self hB.ne',one_mul] using (hb.div_const B).mul_const (W B)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [hleft,hb.eventually (lt_mem_nhds hB),ht.eventually (lt_mem_nhds hc)] with n hn hp hz
    have h:=label_radial_scale (η:=FactorIndex) hG F (freeFace i) hτ (div_pos hp hB) ((div_le_one hB).mpr hn) (spike B (registry i))
    have he : (b n/B)•spike B (registry i)=spike (b n) (registry i):=by simp only [spike,smul_smul,div_mul_cancel₀ _ hB.ne']
    rw [he] at h;exact hz.trans_le h
  · intro c hc
    have he : 0<(c-W B)/2:=by change W B<c at hc;linarith
    filter_upwards [upper_near_label (η:=FactorIndex) hG F (freeFace i) hτ _ hs he] with n hn
    apply hn.trans_lt
    change W B+(c-W B)/2<c
    change W B<c at hc;linarith

end
end ConfidenceBalls.Contact
