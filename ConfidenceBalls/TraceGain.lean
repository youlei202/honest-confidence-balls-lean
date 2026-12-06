module

public import ConfidenceBalls.TraceGainScreen

/-! Uniform proportional gain when the trusted trace is bounded by the
confidence exponent times the largest eigenvalue. The gain is uniform
over all target and diagnostic dimensions and both eigenbases. -/

@[expose] public section

namespace ConfidenceBalls.TraceGain

open Set Real Matrix TraceGaussian TraceQuantile TraceExperiment TraceEnvelope MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Matrix

noncomputable section

private theorem threshold_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {D L σ x : ℝ} (hD : 0≤D) (hL : 0≤L) (hσ : 0≤σ) (hx : 0≤x)
    (hx' : x≤2*L) (ht : S.trace≤D*(L*σ)) (ho : ‖mat S‖≤σ) :
    detectable (TraceExperiment.spectrum S hS) x≤(8*D+32)*(L*σ) := by
  let g := L*σ
  have hg : 0≤g := mul_nonneg hL hσ
  have hsq := (trace_square_bound hS).trans (mul_le_mul ho ht hS.trace_nonneg hσ)
  have hc : (S*S).trace*x≤((D+1)*g)^2 := by
    calc
      _ ≤ (σ*(D*(L*σ)))*(2*L) := mul_le_mul hsq hx' hx (by positivity)
      _ = (2*D)*g^2 := by dsimp [g]; ring
      _ ≤ (D+1)^2*g^2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg D]) (sq_nonneg g)
      _ = _ := (mul_pow ..).symm
  have hsqrt : √((S*S).trace*x)≤(D+1)*g := (sqrt_le_iff).mpr ⟨by positivity,hc⟩
  have hl := mul_le_mul ho hx' hx hσ
  change 8*√((S*S).trace*x)+12*‖mat S‖*x ≤ _
  dsimp only [g] at hsqrt
  linarith

private theorem budget (L : ℝ) :
    ENNReal.ofReal (exp (-(L+log 2)))+ENNReal.ofReal (exp (-(L+log 2)))=ENNReal.ofReal (exp (-L)) := by
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,neg_add,exp_add,exp_neg (log 2),
    exp_log (by norm_num : (0:ℝ)<2)]
  congr 1
  ring

universe u v

/-- Finite-sample, dimension-uniform proportional improvement in the
bounded-trace regime, measured against the entropy-calibrated Gaussian
benchmark. The confidence ball is honest for every diagnostic bias. -/
theorem bounded_gain {D α : ℝ} (hD : 0≤D) (hα : 0<α) :
    ∃ (γ L₀ : ℝ), 0<γ ∧ γ<1 ∧
    ∀ {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {C : Matrix ι ι ℝ} (_ : C.PosSemidef) (K : Matrix ι κ ℝ)
      {T : Matrix ι ι ℝ} (hT : T.PosSemidef) (_ : T=C+K*Kᵀ) (_ : T≠0) {L : ℝ},
      L₀≤L → T.trace≤D*(L*‖mat T‖) → α*(L*‖mat T‖)≤(K*Kᵀ).trace →
      Experiment.radius (original C K) Prod.fst univ {p | p.2=0} (ENNReal.ofReal (exp (-L))) ≤
        ENNReal.ofReal (√((1-γ)*matrixBound 0 hT L)) := by
  let M := max 4 (16/α)
  let W := 8*D+32
  let H := 4+2*D
  let e := min 1 (α/(4*M*W))
  let p := e*α/(8*H)
  let γ := min (1/2) p
  let L₀ := max 1 (max (log 2) (log 2/p))
  have hM : 4≤M := le_max_left ..
  have hM0 : 0<M := by linarith
  have hW : 0<W := by dsimp [W]; linarith
  have hH : 0<H := by dsimp [H]; linarith
  have he0 : 0<e := lt_min (by norm_num) (by positivity)
  have he1 : e≤1 := min_le_left ..
  have hew : e*(4*M*W)≤α := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have hma : 16≤M*α := (div_le_iff₀ hα).mp (le_max_right ..)
  have hp : 0<p := by dsimp [p]; positivity
  have hγ : 0<γ := lt_min (by norm_num) hp
  have hγ1 : γ<1 := (min_le_left ..).trans_lt (by norm_num)
  refine ⟨γ,L₀,hγ,hγ1,?_⟩
  intro ι κ _ _ _ _ C hC K T hT heq hn L hL0 htr hgain
  let σ := ‖mat T‖
  let g := L*σ
  let x := L+log 2
  let U := matrixBound 0 hT L
  let a := hT.isHermitian.eigenvalues
  have hl0 : 0≤log 2 := log_nonneg (by norm_num)
  have hL : 0<L := (zero_lt_one.trans_le (le_max_left ..)).trans_le hL0
  have hlL : log 2≤L := ((le_max_left ..).trans (le_max_right ..)).trans hL0
  have hlp : log 2≤L*p := (div_le_iff₀ hp).mp (((le_max_right ..).trans (le_max_right ..)).trans hL0)
  have hx : 0<x := add_pos_of_pos_of_nonneg hL hl0
  have hx' : x≤2*L := by dsimp [x];linarith
  have hg : 0≤g := mul_nonneg hL.le (norm_nonneg _)
  obtain ⟨h,hh,hen,hcen,hLU,_,hu0,hu1⟩ := center_calibration hT hn hL
  have hU0 : 0≤U := (by positivity : 0≤2*L*‖mat T‖).trans hu0
  have hUH : U≤H*g := by
    change U≤(4+2*D)*(L*‖mat T‖)
    dsimp only [U];linarith
  obtain ⟨Q,hQ,hP,hs,hkeep⟩ := tilted_projection hC K T hT heq hM hh hen
  let F := K*Q
  let S := F*Fᵀ
  let w := detectable (TraceExperiment.spectrum S (gram_nonneg F)) x
  let r := gainWidth a h e M x S.trace w
  have hS0 : 0≤S.trace := (gram_nonneg F).trace_nonneg
  have hkeep' : α*g/2≤S.trace := by
    have hc : 8*L/M≤α*L/2 := (div_le_iff₀ hM0).mpr (by nlinarith [mul_le_mul_of_nonneg_right hma hL.le])
    have h' := mul_le_mul_of_nonneg_left hc (norm_nonneg (mat T))
    change (K*Kᵀ).trace-‖mat T‖*(8*L/M)≤S.trace at hkeep
    dsimp [g,σ]; linarith
  have hb := pruned_bounds hC K hQ hP
  rw [← heq] at hb
  have hw : w≤W*g := threshold_bound (gram_nonneg F) hD hL.le (norm_nonneg _) hx.le hx' (hb.1.trans htr) hb.2
  have hec : e≤2*e-e^2 := by nlinarith [mul_nonneg he0.le (sub_nonneg.mpr he1)]
  have hecm : e*α*g/2 ≤ (2*e-e^2)*S.trace := by
    have hterm := mul_le_mul_of_nonneg_left hkeep' he0.le
    linarith [mul_le_mul_of_nonneg_right hec hS0]
  have hcost : e^2*M*w ≤ e*α*g/4 := by
    have h1 := mul_le_mul_of_nonneg_left hw (show 0≤e^2*M by positivity)
    have h2 := mul_le_mul_of_nonneg_right hew (mul_nonneg he0.le hg)
    linarith
  have hstat : h*U-Spectral.logMoment a 0 h=L := by
    change TraceQuantile.center a 0 h=U at hcen
    rw [← hcen]; exact (tilt_identity a 0 hh.2).trans hen
  have hov : log 2≤h*((e*α/8)*g) := by
    calc
      log 2 ≤ L*p := hlp
      _ ≤ (h*(H*g))*p := mul_le_mul_of_nonneg_right (hLU.trans (mul_le_mul_of_nonneg_left hUH hh.1.le)) hp.le
      _ = _ := by dsimp [p]; field_simp
  have hbase : (x+Spectral.logMoment a 0 h)/h≤U+(e*α/8)*g := by
    apply (div_le_iff₀ hh.1).mpr
    dsimp only [x];linarith
  have hcap : γ*U ≤ (e*α/8)*g := by
    calc
      γ*U ≤ p*(H*g) := mul_le_mul (min_le_right ..) hUH hU0 hp.le
      _ = _ := by dsimp [p]; field_simp
  have hr : r≤(1-γ)*U := by dsimp only [r,gainWidth]; linarith
  have hf := finite_gain hC K hT heq hQ hP hh hM0.le (he0.le.trans hec) hx hs
  change Experiment.feasible (original C K) Prod.fst univ {p | p.2=0} (ENNReal.ofReal √r)
    (ENNReal.ofReal (exp (-x))+ENNReal.ofReal (exp (-x))) at hf
  rw [show ENNReal.ofReal (exp (-x))+ENNReal.ofReal (exp (-x))=ENNReal.ofReal (exp (-L)) from budget L] at hf
  exact (sInf_le hf).trans (ENNReal.ofReal_le_ofReal (sqrt_le_sqrt hr))

end
end ConfidenceBalls.TraceGain
