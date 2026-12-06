module

public import ConfidenceBalls.GaussianOrbitLengths
public import Mathlib.Order.WellQuasiOrder

/-! Spectral truncation of diagonal bias Grams. The estimate is uniform over
the unbounded cone of diagonal entries. Bounded monotone objectives on a
finite product of discretized axes admit a common finite truncation by
Dickson's lemma. The length estimate controls the discretization error. -/

@[expose] public section

namespace ConfidenceBalls.MultiFace

open Set Real Matrix Filter MultiGaussian

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem lattice_truncation (f : (ι→ℕ)→ℝ) (hf : Monotone f) (C : ℝ)
    (hC : ∀u,f u≤C) {ε : ℝ} (hε : 0<ε) :
    ∃m : ℕ, ∀u : ι→ℕ,f u≤f (fun i=>min (u i) m)+ε := by
  by_contra! h
  choose v hv using h
  obtain ⟨ψ,hψ⟩:=wellQuasiOrdered_le.exists_monotone_subseq v
  let s:=Set.range (fun n=>f (v (ψ n)))
  have hb : BddAbove s:=⟨C,by rintro _ ⟨n,rfl⟩;exact hC _⟩
  have hn : s.Nonempty:=⟨_,⟨0,rfl⟩⟩
  have ha : sSup s-ε<sSup s:=by linarith
  obtain ⟨_,⟨j,rfl⟩,hj⟩:=exists_lt_of_lt_csSup hn ha
  let m:=max j (Finset.univ.sup (v (ψ j)))
  have hjm : j≤m:=le_max_left _ _
  have hvec : v (ψ j)≤fun i=>min (v (ψ m) i) (ψ m) := by
    intro i
    apply le_min (hψ j m hjm i)
    exact (Finset.le_sup (f := v (ψ j)) (Finset.mem_univ i)).trans ((le_max_right _ _).trans (ψ.strictMono.id_le m))
  have hl:=hf hvec
  have hu : f (v (ψ m))≤sSup s:=le_csSup hb ⟨m,rfl⟩
  linarith [hv (ψ m)]

theorem diagonal_mono {G : Full ι} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ)
    {x y : ι→ℝ} (hxy : x≤y) :
    configurationValue G τ (diagonal x)≤configurationValue G τ (diagonal y) := by
  apply configuration_mono hG hτ
  rw [Matrix.diagonal_sub]
  exact Matrix.PosSemidef.diagonal (fun i=>sub_nonneg.mpr (hxy i))

theorem truncate_diagonal {G : Full ι} (hG : G.PosDef) (hwhite : diag G=1)
    {τ ε : ℝ} (hτ : 0<τ) (hε : 0<ε) :
    ∃ b : ℝ,0≤b ∧ ∀x : ι→ℝ,(∀i,0≤x i) →
      configurationValue G τ (diagonal x)≤configurationValue G τ (diagonal (fun i=>min (x i) b))+ε := by
  let k:=(Fintype.card ι:ℝ)+1
  let C:=configurationBound G τ
  let a:=min 1 (ε/(2*k*(|C|+1)))
  have hk : 0<k:=by dsimp only [k];positivity
  have hden : 0<2*k*(|C|+1):=by positivity
  have ha : 0<a:=lt_min zero_lt_one (div_pos hε hden)
  have he : a*(2*k*(|C|+1))≤ε:=(le_div_iff₀ hden).mp (min_le_right _ _)
  have hc : k*a*C≤ε/2:=by
    nlinarith [mul_nonneg (mul_nonneg hk.le ha.le) (sub_nonneg.mpr (le_abs_self C)),mul_nonneg hk.le ha.le]
  let f (z : ι→ℕ):=configurationValue G τ (diagonal (fun i=>a^2*(z i:ℝ)))
  have hf : Monotone f:=fun _ _ h=>diagonal_mono hG hτ (fun i=>mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h i)) (sq_nonneg _))
  obtain ⟨m,hm⟩:=lattice_truncation f hf C (fun _=>configuration_le_cap hG hτ _) (half_pos hε)
  refine ⟨a^2*(m:ℝ),by positivity,?_⟩
  intro x hx
  let q (i : ι):=⌊x i/a^2⌋₊
  let y (i : ι):=a^2*(q i:ℝ)
  have ha2 : 0<a^2:=sq_pos_of_pos ha
  have hfloor (i : ι) : y i≤x i:=by
    have hh:=Nat.floor_le (div_nonneg (hx i) ha2.le : 0≤x i/a^2)
    exact (mul_comm _ _).trans_le ((le_div_iff₀ ha2).mp hh)
  have hceil (i : ι) : x i≤y i+a^2:=by
    have hh:=Nat.lt_floor_add_one (x i/a^2)
    have h':=le_of_lt ((div_lt_iff₀ ha2).mp hh)
    rw [add_mul,one_mul] at h'
    dsimp only [y,q];nlinarith only [h']
  have hl : configurationValue G τ (diagonal x)≤(1+k*a)*f q :=
    (diagonal_mono hG hτ hceil).trans (diagonal_stability hG hwhite hτ ha (min_le_left _ _) y (fun i=>by dsimp [y];positivity))
  have hcap : f (fun i=>min (q i) m)≤configurationValue G τ (diagonal (fun i=>min (x i) (a^2*(m:ℝ)))) := by
    apply diagonal_mono hG hτ
    intro i
    apply le_min
    · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) ha2.le).trans (hfloor i)
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _)) ha2.le
  have hall:=mul_le_mul_of_nonneg_left (configuration_le_cap hG hτ (diagonal y)) (mul_nonneg hk.le ha.le)
  change k*a*f q≤k*a*C at hall
  linarith [hm q]

end
end ConfidenceBalls.MultiFace
