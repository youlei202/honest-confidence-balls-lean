module

public import ConfidenceBalls.ContactGaussianAttainment
public import ConfidenceBalls.ContactGaussianSelection

/-! The maximal common diagnostic automatically has two active constraints
and the supporting Gaussian tests. All claims in this file start from the
design, not from a supplied contact certificate. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

private theorem small_mix (x y : ℝ) (hx : x<1) : ∃ t : ℝ, 0<t ∧ t<1 ∧ (1-t)*x+t*y<1 := by
  have hh : Tendsto (fun t : ℝ=>(1-t)*x+t*y) (𝓝 0) (𝓝 x) := by
    simpa using ((show Continuous (fun t : ℝ=>(1-t)*x+t*y) by fun_prop).continuousAt (x := 0)).tendsto
  have ht : ∀ᶠ t : ℝ in 𝓝[>]0, 0<t := self_mem_nhdsWithin
  have ho : ∀ᶠ t : ℝ in 𝓝[>]0, t<1 := (gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  exact (ht.and (ho.and ((hh.eventually (gt_mem_nhds hx)).filter_mono nhdsWithin_le_nhds))).exists

private theorem fixed_rank_convex (a : η) {G : Matrix ι ι ℝ} (hG : G.PosDef) {τ b : ℝ} (hτ : 0<τ) (hb : 0≤b) (e : ι→ℝ) :
    ConvexOn ℝ {H : Matrix ι ι ℝ | H.PosDef} (rankRate η τ G e b) := by
  refine ⟨convex_spd,?_⟩
  intro X hx Y hy s t hs ht hst
  have hh:=(rank_convex a hτ hG e).2 (show (X,b)∈({H : Matrix ι ι ℝ | H.PosDef} ×ˢ Ici 0) from ⟨hx,hb⟩)
    (show (Y,b)∈({H : Matrix ι ι ℝ | H.PosDef} ×ˢ Ici 0) from ⟨hy,hb⟩) hs ht hst
  change rankRate η τ G e (s*b+t*b) (s • X+t • Y)≤_ at hh
  rwa [← add_mul,hst,one_mul] at hh

private theorem tight_pair {V : Type*} [AddCommGroup V] [Module ℝ V] {S : Set V} {f g : V→ℝ}
    (hf : ConvexOn ℝ S f) (hg : ConvexOn ℝ S g) {x : V} (hx : x∈S) (hfx : f x≤1) (hgx : g x≤1)
    (sf : ∃y∈S,f y<1) (sg : ∃y∈S,g y<1) (hsep : ∀ y∈S, f y<1 → 1≤g y) : f x=1 ∧ g x=1 := by
  have pt {F G : V→ℝ} (hF : ConvexOn ℝ S F) (hG : ConvexOn ℝ S G) (hgx' : G x≤1)
      (sG : ∃y∈S,G y<1) (hn : ∀ y∈S,F y<1→1≤G y) : 1≤F x := by
    by_contra! h
    obtain ⟨y,hy,hgy⟩:=sG
    obtain ⟨t,ht,ht',htF⟩:=small_mix (F x) (F y) h
    have hu : 0≤1-t := by linarith
    have heq : (1-t)+t=1 := by ring
    let z:=(1-t) • x+t • y
    have hz : z∈S := hF.1 hx hy hu ht.le heq
    have hzF : F z≤(1-t)*F x+t*F y := hF.2 hx hy hu ht.le heq
    have hzG : G z≤(1-t)*G x+t*G y := hG.2 hx hy hu ht.le heq
    have hi:=hn z hz (hzF.trans_lt htF)
    nlinarith only [hi,hzG,mul_le_mul_of_nonneg_left hgx' hu,mul_lt_mul_of_pos_left hgy ht]
  exact ⟨le_antisymm hfx (pt hf hg hgx sg hsep),le_antisymm hgx (pt hg hf hfx sf
    (fun y hy hgy=>le_of_not_gt (fun hfy=>hgy.not_ge (hsep y hy hfy))))⟩

theorem maximal_contact (a : η) {G : Matrix ι ι ℝ} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ)
    {e f : ι→ℝ} (hf : f≠0) (he : ∃i,e i=1) (hsep : ∀j,e j=0 ∨ f j=0) :
    ∃ c : SupportingContact {H : Matrix ι ι ℝ | H.PosDef}
      (fun z=>rankRate η τ G e z.2 z.1) (freeRate η τ G f),
      (c.point,c.bias)∈commonDiagnostics η τ G e f ∧ ∀ z∈commonDiagnostics η τ G e f, z.2≤c.bias := by
  obtain ⟨⟨H,b⟩,⟨hH,hb,hN,hC⟩,hb',hmax⟩:=greatest_common a hG hτ hf he hsep
  have ns (X : Matrix ι ι ℝ) (hx : X.PosDef) (hn : rankRate η τ G e b X<1) : 1≤freeRate η τ G f X := by
    by_contra! hg
    obtain ⟨t,ht,ht',hn'⟩:=small_mix (rankRate η τ G e b X) (rankRate η τ G e (b+1) X) hn
    have h₀ : 0≤1-t := by linarith
    have h₁ : 1-t+t=1 := by ring
    have hh:=(rank_convex a hτ hG e).2 (show (X,b)∈({H : Matrix ι ι ℝ | H.PosDef} ×ˢ Ici 0) from ⟨hx,hb⟩)
      (show (X,b+1)∈({H : Matrix ι ι ℝ | H.PosDef} ×ˢ Ici 0) from ⟨hx,by change 0≤b+1;linarith⟩) h₀ ht.le h₁
    change rankRate η τ G e ((1-t)*b+t*(b+1)) ((1-t) • X+t • X)≤_ at hh
    rw [← add_smul,h₁,one_smul,show (1-t)*b+t*(b+1)=b+t by ring] at hh
    have hv:=hmax (X,b+t) ⟨hx,add_nonneg hb ht.le,(hh.trans hn'.le),hg.le⟩
    change b+t≤b at hv
    linarith
  have sf : ∃ X : Matrix ι ι ℝ, X∈{H | H.PosDef} ∧ rankRate η τ G e b X<1 :=
    ⟨tiltedDiagnostic τ b G e,tiltedDiagnostic_posDef hτ hb hG e,(typical_rank a hG hτ hb e).trans_lt zero_lt_one⟩
  have sg : ∃ X : Matrix ι ι ℝ, X∈{H | H.PosDef} ∧ freeRate η τ G f X<1 := by
    have hh:=(central_trial a hτ hG hG f).2
    rw [divergence_self hG,mul_zero] at hh
    exact ⟨τ • G,hG.smul hτ,hh.trans_lt zero_lt_one⟩
  obtain ⟨hn,hc⟩:=tight_pair (fixed_rank_convex a hG hτ hb e) (free_convex a hτ hG hf) hH hN hC sf sg ns
  obtain ⟨c,hp,hb''⟩:=certificate_at_boundary a hτ hb' hG hH hf hn hc ns
  refine ⟨c,?_,?_⟩
  · rw [hp,hb''];exact ⟨hH,hb,hN,hC⟩
  · rw [hb''];exact hmax

end
end ConfidenceBalls.Contact
