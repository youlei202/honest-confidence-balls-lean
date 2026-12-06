module

public import ConfidenceBalls.RawRegistryRegularDesign

/-! Compactification of effective bias length turns sequential Gaussian
bounds into simultaneous exact-shell and covariance-dilation bounds
away from the tangency threshold. -/

@[expose] public section

namespace ConfidenceBalls.Raw.Registry

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian MultiFace Contact
open scoped ENNReal Topology

noncomputable section

def ordinaryTarget (F : ℝ→ℝ) (M : ℝ) (b : ℕ→ℝ) (W : ℝ) : Prop :=
  (∃B,Tendsto b atTop (𝓝 B) ∧ W=F B) ∨ (Tendsto b atTop atTop ∧ W=M)

theorem ordinary_subsequence (F : ℝ→ℝ) (M : ℝ) (P : ℕ→ℝ→ℝ→Prop)
    (h : ∀(b : ℕ→ℝ),(∀n,0≤b n)→∀W,ordinaryTarget F M b W→∀ᶠ n in atTop,P n (b n) W)
    (φ : ℕ→ℕ) (hφ : StrictMono φ) (b : ℕ→ℝ) (hb : ∀n,0≤b n) {W : ℝ} (hw : ordinaryTarget F M b W) :
    ∀ᶠ n in atTop,P (φ n) (b n) W := by
  have reduced : ∃z : ℕ→ℝ,(∀n,0≤z n) ∧ ordinaryTarget F M z W ∧ ∀n,z (φ n)=b n := by
    rcases hw with ⟨B,hB,he⟩|⟨hi,he⟩
    · obtain ⟨z,hz,hval,hr⟩:=fill_sequence φ hφ b (fun _=>B) hB tendsto_const_nhds
      have hB₀ : 0≤B:=le_of_tendsto_of_tendsto' tendsto_const_nhds hB hb
      refine ⟨z,?_,Or.inl ⟨B,hz,he⟩,hval⟩
      intro n;rcases hr n with ⟨m,hm⟩|⟨m,hm⟩;exact hm ▸ hb m;exact hm ▸ hB₀
    · obtain ⟨z,hz,hval,hr⟩:=fill_sequence φ hφ b (fun n=>(n:ℝ)) hi tendsto_natCast_atTop_atTop
      refine ⟨z,?_,Or.inr ⟨hz,he⟩,hval⟩
      intro n;rcases hr n with ⟨m,hm⟩|⟨m,hm⟩;exact hm ▸ hb m;exact hm ▸ Nat.cast_nonneg m
  obtain ⟨z,hz,hm,he⟩:=reduced
  exact (hφ.tendsto_atTop.eventually (h z hz W hm)).mono fun n hn=>he n ▸ hn

theorem uniform_ordinary {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) {τ : ℝ} (hτ : 0<τ) (i j : Fin 2) (hij : i≠j)
    (P : ℕ→ℝ→ℝ→Prop) (hmono : ∀ᶠ n in atTop,∀b≥0,Monotone (P n b))
    (h : ∀(b : ℕ→ℝ),(∀n,0≤b n)→∀W, ordinaryTarget (fun B=>closedCurve (diffCov Γ) τ B i j) (Revealed.pairBound (diffCov Γ) τ i) b W→
      ∀ε>0,∀ᶠ n in atTop,P n (b n) (W+ε)) {s ε : ℝ} (hs : 0<s) (hε : 0<ε) :
    ∀ᶠ n in atTop,∀b≥0,s≤|b-threshold Γ τ i j|→P n b (closedCurve (diffCov Γ) τ b i j+ε) := by
  by_contra! hbad
  obtain ⟨φ,hφ,hp⟩:=extraction_of_frequently_atTop hbad
  choose b hb hsep hfail using hp
  obtain ⟨ψ,hψ,hconv⟩:=nonnegative_subsequence b hb
  let ns:=φ ∘ ψ
  let x:=b ∘ ψ
  let F:=fun b=>closedCurve (diffCov Γ) τ b i j
  let M:=Revealed.pairBound (diffCov Γ) τ i
  have hx t : 0≤x t:=hb _
  have chooseW : ∃W,ordinaryTarget F M x W ∧ Tendsto (fun n=>F (x n)) atTop (𝓝 W) := by
    rcases hconv with ⟨B,_,hB⟩|hI
    · have hT : s≤|B-threshold Γ τ i j|:=le_of_tendsto_of_tendsto' tendsto_const_nhds ((hB.sub_const _).abs) (fun n=>hsep _)
      have hoff : B≠threshold Γ τ i j:=by rintro rfl;simp only [sub_self,abs_zero] at hT;linarith
      exact ⟨F B,Or.inl ⟨B,hB,rfl⟩,regular_curve hΓ hτ i j hij x hx hB hoff⟩
    · obtain ⟨hl,hd⟩:=design_level hτ
      exact ⟨M,Or.inr ⟨hI,rfl⟩,closed_at_infinity designDimension (designLevel τ) x hτ hl hd
        (congruence_posDef hΓ (delta_injective (ι:=Fin 2))) i j hij hx hI⟩
  obtain ⟨W,hw,ht⟩:=chooseW
  have hns:=hφ.comp hψ
  have hn:=ordinary_subsequence F M (fun n b W=>P n b (W+ε/2)) (fun b hb W hw=>h b hb W hw _ (half_pos hε)) ns hns x hx hw
  obtain ⟨n,hvalid,hmo,hl⟩:=(hn.and ((hns.tendsto_atTop.eventually hmono).and
    (ht.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))))).exists
  apply hfail (ψ n)
  exact hmo _ (hx n) (show W+ε/2≤F (x n)+ε by linarith) hvalid

theorem divide_separation (a : ℕ→ℝ) (ha : Tendsto a atTop (𝓝 1)) (hpos : ∀ᶠ n in atTop,0<a n)
    (T : ℝ) {s : ℝ} (hs : 0<s) :
    ∀ᶠ n in atTop,∀b : ℝ,s≤|b-T|→s/2≤|b/a n-T| := by
  have ht : Tendsto (fun n=>a n*(s/2)+|a n-1| * |T|) atTop (𝓝 (s/2)):=by
    simpa only [one_mul,sub_self,abs_zero,zero_mul,add_zero] using (ha.mul_const (s/2)).add ((ha.sub_const 1).abs.mul_const |T|)
  filter_upwards [hpos,ht.eventually (gt_mem_nhds (half_lt_self hs))] with n hn hm
  intro b hb
  by_contra! hf
  have he : b-T=a n*(b/a n-T)+(a n-1)*T:=by field_simp;ring
  have hh:=abs_add_le (a n*(b/a n-T)) ((a n-1)*T)
  rw [← he,abs_mul,abs_mul,abs_of_pos hn] at hh
  linarith only [hh,hb,hm,mul_lt_mul_of_pos_left hf hn]

theorem uniform_dilation {Γ : Full (Fin 2)} (hΓ : Γ.PosDef) {τ : ℝ} (hτ : 0<τ) (i j : Fin 2) (hij : i≠j)
    (a c : ℕ→ℝ) (ha : Tendsto a atTop (𝓝 1)) (hc : Tendsto c atTop (𝓝 1)) {s ε : ℝ} (hs : 0<s) (hε : 0<ε) :
    ∀ᶠ n in atTop,∀b≥0,s≤|b-threshold Γ τ i j|→
      a n*closedCurve (diffCov Γ) τ (b/a n) i j≤c n*closedCurve (diffCov Γ) τ (b/c n) i j+ε := by
  by_contra! hbad
  obtain ⟨φ,hφ,hp⟩:=extraction_of_frequently_atTop hbad
  choose b hb hsep hfail using hp
  obtain ⟨ψ,hψ,hconv⟩:=nonnegative_subsequence b hb
  let ns:=φ ∘ ψ
  let x:=b ∘ ψ
  let F:=fun b=>closedCurve (diffCov Γ) τ b i j
  have hns:=hφ.comp hψ
  have hx t : 0≤x t:=hb _
  let target (z : ℕ→ℝ) (W : ℝ):=Tendsto (fun n=>z (ns n)*F (x n/z (ns n))) atTop (𝓝 W)
  have both : ∃W,∀(z : ℕ→ℝ),Tendsto z atTop (𝓝 1)→target z W := by
    rcases hconv with ⟨B,_,hB⟩|hI
    · have hT : s≤|B-threshold Γ τ i j|:=le_of_tendsto_of_tendsto' tendsto_const_nhds ((hB.sub_const _).abs) (fun n=>hsep _)
      have hoff : B≠threshold Γ τ i j:=by rintro rfl;simp only [sub_self,abs_zero] at hT;linarith
      refine ⟨F B,?_⟩
      intro z hz
      have hz' : Tendsto (fun n=>z (ns n)) atTop (𝓝 1):=hz.comp hns.tendsto_atTop
      change Tendsto x atTop (𝓝 B) at hB
      let y n:=max (x n/z (ns n)) 0
      have hv : Tendsto y atTop (𝓝 B):=by
        have H:=(hB.div hz' one_ne_zero).max (tendsto_const_nhds (x:=(0:ℝ)))
        rw [div_one,max_eq_left (le_of_tendsto_of_tendsto' tendsto_const_nhds hB hx)] at H
        exact H.congr (fun _=>rfl)
      have hc':=regular_curve hΓ hτ i j hij y (fun _=>le_max_right ..) hv hoff
      change Tendsto (fun n=>F (y n)) atTop (𝓝 (F B)) at hc'
      apply (show Tendsto (fun n=>z (ns n)*F (y n)) atTop (𝓝 (F B)) by simpa only [one_mul] using hz'.mul hc').congr'
      filter_upwards [hz'.eventually (lt_mem_nhds one_pos)] with n hn
      dsimp only [y];rw [max_eq_left (div_nonneg (hx n) hn.le)]
    · let M:=Revealed.pairBound (diffCov Γ) τ i
      refine ⟨M,?_⟩
      intro z hz
      have hz' : Tendsto (fun n=>z (ns n)) atTop (𝓝 1):=hz.comp hns.tendsto_atTop
      change Tendsto x atTop atTop at hI
      have hy : Tendsto (fun n=>x n/z (ns n)) atTop atTop:=by
        have hInv:=hz'.inv₀ one_ne_zero
        rw [inv_one] at hInv
        exact (hInv.pos_mul_atTop one_pos hI).congr (fun n=>(div_eq_inv_mul ..).symm)
      let y n:=max (x n/z (ns n)) 0
      have hye : ∀ᶠ n in atTop,y n=x n/z (ns n):=(hy.eventually_ge_atTop 0).mono fun _ hn=>max_eq_left hn
      obtain ⟨hl,hd⟩:=design_level hτ
      have hc':=closed_at_infinity designDimension (designLevel τ) y hτ hl hd
        (congruence_posDef hΓ (delta_injective (ι:=Fin 2))) i j hij (fun _=>le_max_right ..) (hy.congr' (hye.mono (fun _ h=>h.symm)))
      change Tendsto (fun n=>F (y n)) atTop (𝓝 M) at hc'
      apply (show Tendsto (fun n=>z (ns n)*F (y n)) atTop (𝓝 M) by simpa only [one_mul] using hz'.mul hc').congr'
      exact hye.mono fun n he=>congrArg (fun t=>z (ns n)*F t) he
  obtain ⟨W,hw⟩:=both
  have hu:=((hw a ha).sub (hw c hc))
  rw [sub_self] at hu
  obtain ⟨n,hn⟩:=(hu.eventually (gt_mem_nhds hε)).exists
  have hf:=hfail (ψ n)
  change a (ns n)*F (x n/a (ns n))-c (ns n)*F (x n/c (ns n))<ε at hn
  change c (ns n)*F (x n/c (ns n))+ε<a (ns n)*F (x n/a (ns n)) at hf
  linarith only [hf,hn]

end
end ConfidenceBalls.Raw.Registry
