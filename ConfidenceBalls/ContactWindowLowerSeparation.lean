module

public import ConfidenceBalls.ContactWindowLowerFactors

/-! Uniform conditional separation over the entire shrinking observation
box. The empirical Gram, residual radii and regression weights can all
move with the dimension. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian MultiFace TraceGaussian LabelReflection
open scoped ENNReal Topology

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem separation_joint (p : ι→ℝ) :
    Continuous (fun x : Matrix κ κ ℝ×(ι→ℝ)×(ι→κ→ℝ)=>separation x.1 p x.2.1 x.2.2) := by
  unfold separation pooledWeight Gram.loss Matrix.mulVec dotProduct
  fun_prop

omit [DecidableEq κ] in
theorem subtract_residuals (H : Matrix κ κ ℝ) (p a : ι→ℝ) (w : ι→κ→ℝ) (hp : ∑j,p j=1) (e : ℝ) :
    separation H p (fun j=>a j-e) w=separation H p a w-e := by
  have he (j : ι) : p j*(Gram.loss H (w j)+(a j-e))=p j*(Gram.loss H (w j)+a j)-p j*e:=by ring
  simp only [separation,he,Finset.sum_sub_distrib,←Finset.sum_mul,hp,one_mul];ring

omit [DecidableEq κ] in
theorem shrinking_box_neighborhood {X : ℕ→Type*} (P : (n:ℕ)→Set (X n)) (Y : (n:ℕ)→X n→Matrix κ κ ℝ)
    {H : Matrix κ κ ℝ} {hs : ℕ→Matrix κ κ ℝ} (hc : Tendsto hs atTop (𝓝 H))
    {a : ℕ→ℝ} (ha : Tendsto a atTop (𝓝 0)) (hb : ∀ᶠ n in atTop,∀x∈P n,∀i j, |Y n x i j-hs n i j|≤a n)
    {U : Set (Matrix κ κ ℝ)} (hU : U∈𝓝 H) :
    ∀ᶠ n in atTop,∀x∈P n,Y n x∈U := by
  let H':κ→κ→ℝ:=H
  change U∈𝓝 H' at hU
  obtain ⟨ε,hε,he⟩:=Metric.nhds_basis_closedBall.mem_iff.mp hU
  have hn : ∀ᶠ n in atTop,@dist (κ→κ→ℝ) _ (hs n) H'≤ε/2:=hc.eventually (Metric.closedBall_mem_nhds H' (half_pos hε))
  filter_upwards [hb,ha.eventually (ge_mem_nhds (half_pos hε)),hn] with n hh hεn hd
  intro x hx;apply he
  have he' : @dist (κ→κ→ℝ) _ (Y n x) (hs n)≤ε/2:=(dist_pi_le_iff (half_pos hε).le).mpr fun i=>(dist_pi_le_iff (half_pos hε).le).mpr (fun j=>(hh x hx i j).trans hεn)
  exact (@dist_triangle (κ→κ→ℝ) _ (Y n x) (hs n) H').trans ((add_le_add he' hd).trans_eq (add_halves ε))

omit [DecidableEq κ] in
private theorem separation_limits {β : Type*} {l : Filter β} {H : Matrix κ κ ℝ} {a : ι→ℝ} {w : ι→κ→ℝ}
    {Hs : β→Matrix κ κ ℝ} {as : β→ι→ℝ} {ws : β→ι→κ→ℝ} (p : ι→ℝ)
    (hH : Tendsto Hs l (𝓝 H)) (ha : Tendsto as l (𝓝 a)) (hw : Tendsto ws l (𝓝 w)) :
    Tendsto (fun n=>separation (Hs n) p (as n) (ws n)) l (𝓝 (separation H p a w)) := by
  have hw' j:=tendsto_pi_nhds.mp hw j
  have ha' j:=tendsto_pi_nhds.mp ha j
  have loss (t : β→κ→ℝ) {y : κ→ℝ} (ht : Tendsto t l (𝓝 y)) :
      Tendsto (fun n=>Gram.loss (Hs n) (t n)) l (𝓝 (Gram.loss H y)) := by
    have hc : Continuous (fun z : Matrix κ κ ℝ×(κ→ℝ)=>Gram.loss z.1 z.2):=by unfold Gram.loss Matrix.mulVec dotProduct;fun_prop
    exact hc.continuousAt.tendsto.comp (hH.prodMk_nhds ht)
  have huv : Tendsto (fun n=>pooledWeight p (ws n)) l (𝓝 (pooledWeight p w)):=
    tendsto_finsetSum Finset.univ (fun j _=> (hw' j).const_smul (p j))
  unfold separation
  exact (tendsto_finsetSum Finset.univ (fun j _=> ((loss _ (hw' j)).add (ha' j)).const_mul (p j))).sub (loss _ huv)

omit [DecidableEq κ] in
private theorem box_gap_neighborhood {v : ℕ→ℝ} {w : ι→κ→ℝ} {ws : ℕ→ι→κ→ℝ}
    (hv : Tendsto v atTop (𝓝 1)) (hw : Tendsto ws atTop (𝓝 w)) {H : Matrix κ κ ℝ} (p a : ι→ℝ) {c : ℝ}
    (hc : c<separation H p a w) :
    ∃ (s : ℕ→Prop) (t : Matrix κ κ ℝ→Prop), (∀ᶠ n in atTop,s n) ∧ {X | t X}∈𝓝 H ∧
      ∀{n X},s n→t X→c<separation X p (v n • a) (ws n) := by
  let A n:=v n • a
  have ha : Tendsto A atTop (𝓝 a):=by simpa only [one_smul] using hv.smul (tendsto_const_nhds (x:=a))
  let l:=(atTop:Filter ℕ) ×ˢ 𝓝 H
  have he : Tendsto (fun z : ℕ×Matrix κ κ ℝ=>separation z.2 p (A z.1) (ws z.1)) l (𝓝 (separation H p a w)) :=
    separation_limits p tendsto_snd (ha.comp tendsto_fst) (hw.comp tendsto_fst)
  obtain ⟨u,hu,t,hz,hh⟩:=eventually_prod_iff.mp (he.eventually (lt_mem_nhds hc))
  exact ⟨u,t,hu,hz,fun a b=>hh a b⟩

omit [DecidableEq κ] in
theorem moving_box_gap (d : ℕ→ℕ) (L : ℕ→ℝ) (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n=>(d n:ℝ)/L n) atTop (𝓝 1)) (P : (n:ℕ)→Set (Fin (d n)→κ→ℝ))
    {H : Matrix κ κ ℝ} {hs : ℕ→Matrix κ κ ℝ} (hc : Tendsto hs atTop (𝓝 H)) {C : ℝ}
    (hb : ∀ᶠ n in atTop,∀x∈P n,∀i j, |scaledGram (L n) x i j-hs n i j|≤C/√(L n))
    (p a : ι→ℝ) {w : ι→κ→ℝ} {ws : ℕ→ι→κ→ℝ} (hw : Tendsto ws atTop (𝓝 w)) {c : ℝ} (hc0 : 0≤c)
    (hgap : c<separation H p a w) :
    ∀ᶠ n in atTop,∀X∈P n,(√(L n*c))^2<separation (Studies.diagGram X) p (fun j=>(d n:ℝ)*a j) (ws n) := by
  let V n:=(d n:ℝ)/L n
  let A n:=V n • a
  obtain ⟨u,t,hu,hz,hh⟩:=box_gap_neighborhood hd hw p a hgap
  have hy:=shrinking_box_neighborhood P (fun n X=>scaledGram (L n) X) hc
    ((tendsto_const_nhds (x:=C)).div_atTop (tendsto_sqrt_atTop.comp hL)) hb hz
  filter_upwards [hu,hy,hL.eventually_gt_atTop 0] with n hu' hy' hl
  intro X hx
  have h : c<separation (scaledGram (L n) X) p (A n) (ws n):=hh hu' (hy' X hx)
  have heG : Studies.diagGram X=(L n) • scaledGram (L n) X:=by
    simp only [scaledGram,smul_smul,mul_inv_cancel₀ hl.ne',one_smul,scatter_matrix];rfl
  have heA : (fun j=>(d n:ℝ)*a j)=(fun j=>L n*(A n j)):=by
    funext j;change _=L n*((d n:ℝ)/L n*a j);field_simp [hl.ne']
  rw [sq_sqrt (mul_nonneg hl.le hc0),heG,heA,separation_scale]
  exact mul_lt_mul_of_pos_left h hl

theorem two_regression_gap {S V : Full κ} (hS : S.PosDef) {H : Matrix κ κ ℝ}
    (hs : MultiFace.diag S=H) (hv : MultiFace.diag V=H) {c a : ℝ}
    (hc : c<Fiber.value H (a • pt S+(1-a) • pt V)) :
    let p : Fin 2→ℝ:=![a,1-a]
    let t : Fin 2→Matrix Unit Unit ℝ:=![conditionalResidual S,conditionalResidual V]
    let w : Fin 2→κ→ℝ:=![conditionalWeights S,conditionalWeights V]
    ∃ b : Fin 2→ℝ, (∀j,b j<t j () ()) ∧ c<separation H p b w := by
  let p : Fin 2→ℝ:=![a,1-a]
  let P : Fin 2→Fiber.Point κ:=![pt S,pt V]
  let t (j : Fin 2):=Fiber.value H (P j)
  let w (j : Fin 2):=H⁻¹*ᵥ(P j).2
  have hH : H.PosDef:=hs ▸ hS.submatrix (Option.some_injective _)
  have hp : ∑j,p j=1:=by simp [p,Fin.sum_univ_two]
  have h := separation_at_gram hH P p
  simp only [Fin.sum_univ_two,p,P,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  have ht : (fun j : Fin 2=>(![conditionalResidual S,conditionalResidual V] j) () ())=t:=by
    funext k;fin_cases k <;> simp [t,P,conditionalResidual,residualBlock,hs,hv]
  have hw : ![conditionalWeights S,conditionalWeights V]=w:=by
    funext k;fin_cases k <;> simp [w,P,conditionalWeights,hs,hv]
  let z:=separation H p t w
  have hz : c<z:=hc.trans_eq h.symm
  let e:=(z-c)/2
  have he : 0<e:=half_pos (sub_pos.mpr hz)
  refine ⟨fun j=>t j-e,fun j=>?_,?_⟩
  · exact (sub_lt_self _ he).trans_eq (congrFun ht j).symm
  · rw [hw,subtract_residuals _ _ _ _ hp];change c<z-e;dsimp only [e];linarith

end
end ConfidenceBalls.Contact
