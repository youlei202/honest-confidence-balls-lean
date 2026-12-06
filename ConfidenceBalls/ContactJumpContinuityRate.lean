module

public import ConfidenceBalls.ContactGaussianPoint
public import ConfidenceBalls.GaussianLabelBounds

/-! Continuity of the Gaussian diagnostic rates under simultaneous changes
of covariance, dimension ratio, observed Gram matrix, and squared bias. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Matrix Set Real Filter MultiGaussian
open scoped Matrix Topology

noncomputable section

variable {ι η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

abbrev RateInput (ι : Type*) := ℝ×Matrix ι ι ℝ×Matrix ι ι ℝ×ℝ

def rankExpr (e : ι→ℝ) (x : RateInput ι) :=
  let v:=x.1
  let G:=x.2.1
  let H:=x.2.2.1
  let b:=x.2.2.2
  let p:=G⁻¹*ᵥe
  let z:=Gram.loss H p
  let k:=positiveRoot v b z
  let W:=dualPrecision v b k H p
  (dualNormal G W*H).trace+v*(log W.det+log G.det)/2-b*(z/k-Gram.loss G⁻¹ e)/2

theorem rank_expr (a : η) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {v b : ℝ} (hv : 0<v) (hb : 0≤b) (e : ι→ℝ) :
    rankRate η v G e b H=rankExpr e (v,G,H,b) := by
  let p:=G⁻¹*ᵥe
  let z:=Gram.loss H p
  let k:=positiveRoot v b z
  let W:=dualPrecision v b k H p
  have ⟨hk,he⟩:=positiveRoot_spec hv hb (Gram.loss_nonneg hH.posSemidef p)
  obtain ⟨eqn,coeff,_⟩:=rank_support_at a hG hH hv hb hk e he
  change rankRate η v G e b H=(dualNormal G W*H).trace-(v*centralCoeff G W⁻¹+b*biasCoeff G W⁻¹ e) at eqn
  change biasCoeff G W⁻¹ e=(z/k-Gram.loss G⁻¹ e)/2 at coeff
  rw [eqn,coeff,centralCoeff,Matrix.det_nonsing_inv,Ring.inverse_eq_inv',log_inv]
  change _=(dualNormal G W*H).trace+v*(log W.det+log G.det)/2-b*(z/k-Gram.loss G⁻¹ e)/2
  ring

private theorem inv_cont {X : Type*} [TopologicalSpace X] {u : X→Matrix ι ι ℝ} {a : X} (hu : ContinuousAt u a)
    (h : (u a).PosDef) : ContinuousAt (fun x=>(u x)⁻¹) a :=
  (continuousAt_matrix_inv (u a) (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ h.det_pos.ne')).comp hu

omit [DecidableEq ι] in
@[fun_prop] private theorem continuous_loss : Continuous (fun z : Matrix ι ι ℝ×(ι→ℝ)=>Gram.loss z.1 z.2) := by
  unfold Gram.loss Matrix.mulVec dotProduct;fun_prop

theorem rankExpr_continuous (e : ι→ℝ) {v b : ℝ} (hv : 0<v) (hb : 0≤b) {G H : Matrix ι ι ℝ} (hG : G.PosDef) (hH : H.PosDef) :
    ContinuousAt (rankExpr e) (v,G,H,b) := by
  let a : RateInput ι := (v,G,H,b)
  let g (x : RateInput ι):=x.2.1
  let h (x : RateInput ι):=x.2.2.1
  let p (x : RateInput ι):=(g x)⁻¹*ᵥe
  let z (x : RateInput ι):=Gram.loss (h x) (p x)
  let k (x : RateInput ι):=positiveRoot x.1 x.2.2.2 (z x)
  let w (x : RateInput ι):=dualPrecision x.1 x.2.2.2 (k x) (h x) (p x)
  have hc : ContinuousAt h a:=continuous_snd.snd.fst.continuousAt
  have gc : ContinuousAt g a:=continuous_snd.fst.continuousAt
  have hi := inv_cont hc hH
  have gi := inv_cont gc hG
  have pc : ContinuousAt p a := by
    exact (show Continuous (fun U : Matrix ι ι ℝ=>U*ᵥe) by fun_prop).continuousAt.comp gi
  have zc : ContinuousAt z a := continuous_loss.continuousAt.comp (hc.prodMk pc)
  have kc : ContinuousAt k a := by unfold k positiveRoot;fun_prop
  have hk : 0<k a := (positiveRoot_spec hv hb (Gram.loss_nonneg hH.posSemidef (p a))).1
  have wc : ContinuousAt w a := by
    unfold w dualPrecision
    exact (continuous_fst.continuousAt.smul hi).add
      ((continuous_snd.snd.snd.continuousAt.div kc hk.ne').smul ((show Continuous (fun s : ι→ℝ=>vecMulVec s s) by unfold Matrix.vecMulVec;fun_prop).continuousAt.comp pc))
  have wp : (w a).PosDef := dual_precision_pos hv hb hk hH _
  have dc : ContinuousAt (fun x=>dualNormal (g x) (w x)) a := (continuousAt_const (y := (1/2:ℝ))).smul (gi.sub wc)
  have tc : ContinuousAt (fun x=>(dualNormal (g x) (w x)*h x).trace) a :=
    (show Continuous (fun u : Matrix ι ι ℝ=>u.trace) by fun_prop).continuousAt.comp (dc.mul hc)
  have ec : ContinuousAt (fun x=>Gram.loss (g x)⁻¹ e) a := continuous_loss.continuousAt.comp (gi.prodMk continuousAt_const)
  have gd : ContinuousAt (fun x=>log (g x).det) a := by
    have d : ContinuousAt (fun x : RateInput ι=>(g x).det) a := (show Continuous (fun M : Matrix ι ι ℝ=>M.det) by fun_prop).continuousAt.comp gc
    exact d.log (show (g a).det≠0 from hG.det_pos.ne')
  have wd : ContinuousAt (fun x=>log (w x).det) a := by
    have d : ContinuousAt (fun x : RateInput ι=>(w x).det) a := (show Continuous (fun M : Matrix ι ι ℝ=>M.det) by fun_prop).continuousAt.comp wc
    exact d.log wp.det_pos.ne'
  change ContinuousAt (fun x=> (dualNormal (g x) (w x)*h x).trace+x.1*(log (w x).det+log (g x).det)/2-x.2.2.2*(z x/k x-Gram.loss (g x)⁻¹ e)/2) a
  exact (tc.add ((continuous_fst.continuousAt.mul (wd.add gd)).div_const 2)).sub
    ((continuous_snd.snd.snd.continuousAt.mul ((zc.div kc hk.ne').sub ec)).div_const 2)

theorem rank_rate_tendsto {α : Type*} {l : Filter α} (a : η) (e : ι→ℝ)
    {v b : ℝ} {G H : Matrix ι ι ℝ} (hv : 0<v) (hb : 0≤b) (hG : G.PosDef) (hH : H.PosDef)
    {vs bs : α→ℝ} {Gs Hs : α→Matrix ι ι ℝ}
    (vs' : Tendsto vs l (𝓝 v)) (Gs' : Tendsto Gs l (𝓝 G)) (Hs' : Tendsto Hs l (𝓝 H)) (bs' : Tendsto bs l (𝓝 b))
    (hvs : ∀ᶠ n in l, 0<vs n) (hGs : ∀ᶠ n in l,(Gs n).PosDef) (hHs : ∀ᶠ n in l,(Hs n).PosDef) (hbs : ∀ᶠ n in l,0≤bs n) :
    Tendsto (fun n=>rankRate η (vs n) (Gs n) e (bs n) (Hs n)) l (𝓝 (rankRate η v G e b H)) := by
  rw [rank_expr a hG hH hv hb]
  apply ((rankExpr_continuous e hv hb hG hH).tendsto.comp (vs'.prodMk_nhds (Gs'.prodMk_nhds (Hs'.prodMk_nhds bs')))).congr'
  filter_upwards [hvs,hGs,hHs,hbs] with n hn hg hh hbn using (rank_expr a hg hh hn hbn e).symm

theorem freeLength_continuous {v : ℝ} {G H : Matrix ι ι ℝ} (hG : G.PosDef) {e : ι→ℝ} (he : e≠0) :
    ContinuousAt (fun x : ℝ×Matrix ι ι ℝ×Matrix ι ι ℝ=>freeLength x.1 x.2.1 x.2.2 e) (v,G,H) := by
  let a : ℝ×Matrix ι ι ℝ×Matrix ι ι ℝ := (v,G,H)
  let g (x : ℝ×Matrix ι ι ℝ×Matrix ι ι ℝ):=x.2.1
  have gi:=inv_cont (show ContinuousAt g a from continuous_snd.fst.continuousAt) hG
  have pc : ContinuousAt (fun x=>(g x)⁻¹*ᵥe) a :=
    (show Continuous (fun U : Matrix ι ι ℝ=>U*ᵥe) by fun_prop).continuousAt.comp gi
  have zc := continuous_loss.continuousAt.comp (continuous_snd.snd.continuousAt.prodMk pc)
  have ec := continuous_loss.continuousAt.comp (gi.prodMk (continuousAt_const (y:=e)))
  have hp := Gram.loss_pos hG.inv he
  exact continuousAt_const.max ((zc.sub (continuous_fst.continuousAt.mul ec)).div (ec.pow 2) (pow_ne_zero 2 hp.ne'))

theorem free_rate_tendsto {α : Type*} {l : Filter α} (a : η) {e : ι→ℝ} (he : e≠0)
    {v : ℝ} {G H : Matrix ι ι ℝ} (hv : 0<v) (hG : G.PosDef) (hH : H.PosDef)
    {vs : α→ℝ} {Gs Hs : α→Matrix ι ι ℝ}
    (vs' : Tendsto vs l (𝓝 v)) (Gs' : Tendsto Gs l (𝓝 G)) (Hs' : Tendsto Hs l (𝓝 H))
    (hvs : ∀ᶠ n in l, 0<vs n) (hGs : ∀ᶠ n in l,(Gs n).PosDef) (hHs : ∀ᶠ n in l,(Hs n).PosDef) :
    Tendsto (fun n=>freeRate η (vs n) (Gs n) e (Hs n)) l (𝓝 (freeRate η v G e H)) := by
  let bs (n : α):=freeLength (vs n) (Gs n) (Hs n) e
  have bs' := (freeLength_continuous hG he).tendsto.comp (vs'.prodMk_nhds (Gs'.prodMk_nhds Hs'))
  rw [(free_affine_support a hv hG hH he).1]
  apply (rank_rate_tendsto a e hv (le_max_left ..) hG hH vs' Gs' Hs' (bs:=bs) bs' hvs hGs hHs (Eventually.of_forall (fun n=>le_max_left ..))).congr'
  filter_upwards [hvs,hGs,hHs] with n hn hg hh using (free_affine_support a hn hg hh he).1.symm

end
end ConfidenceBalls.Contact
