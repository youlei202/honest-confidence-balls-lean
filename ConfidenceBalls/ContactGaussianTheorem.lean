module

public import ConfidenceBalls.ContactGaussianBoundary

/-! The exact maximal-overlap Gaussian tests and their smallest eligible report
for a trusted study and two external studies, with no supplied certificate. -/

@[expose] public section

namespace ConfidenceBalls.Contact

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian
open scoped ENNReal Topology

noncomputable section

def registry (i : Fin 2) : Fin 2→ℝ:=Pi.single i 1

def squaredContact (τ : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :=
  sSup (Prod.snd '' commonDiagnostics (Fin 2) τ G (registry i) (registry j))

private theorem registryContact {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) {τ : ℝ} (hτ : 0<τ)
    (i j : Fin 2) (hij : i≠j) :
    ∃ c : SupportingContact {H : Matrix (Fin 2) (Fin 2) ℝ | H.PosDef}
      (fun z=>rankRate (Fin 2) τ G (registry i) z.2 z.1) (freeRate (Fin 2) τ G (registry j)),
      (c.point,c.bias)∈commonDiagnostics (Fin 2) τ G (registry i) (registry j) ∧ c.bias=squaredContact τ G i j := by
  have hn : registry j≠0 := by intro hh;have he:=congrFun hh j;simp [registry] at he
  have hi : ∃u,registry i u=1 := ⟨i,by simp [registry]⟩
  have hs (r : Fin 2) : registry i r=0 ∨ registry j r=0 := by
    by_cases h : r=i
    · right;subst r;simp [registry,hij]
    · left;simp [registry,h]
  obtain ⟨c,hc,hm⟩:=maximal_contact (0 : Fin 2) hG hτ hn hi hs
  have mem : c.bias∈Prod.snd '' commonDiagnostics (Fin 2) τ G (registry i) (registry j):=⟨_,hc,rfl⟩
  have hup : ∀z∈Prod.snd '' commonDiagnostics (Fin 2) τ G (registry i) (registry j), z≤c.bias := by
    rintro _ ⟨x,hx,rfl⟩;exact hm x hx
  exact ⟨c,hc,le_antisymm (le_csSup ⟨_,hup⟩ mem) (csSup_le ⟨_,mem⟩ hup)⟩

/-- Each vote uses a single precomputed score and the exact greatest feasible
squared bias. The nominal raw error is negligible on the whole one-sided
bounded window. The opposing error is negligible for every bias vector. -/
theorem paper_contact_test {Γ : MultiFace.Full (Fin 2)} (hΓ : Γ.PosDef) {τ : ℝ} (hτ : 0<τ)
    (i j : Fin 2) (hij : i≠j) :
    let G:=studyCov Γ
    let B:=squaredContact τ G i j
    0<B ∧ ∃ H : Matrix (Fin 2) (Fin 2) ℝ, ∃ A : Matrix (Fin 2) (Fin 2) ℝ, ∃ t>0,
    H.PosDef ∧ A.IsSymm ∧ A≠0 ∧ (H,B)∈commonDiagnostics (Fin 2) τ G (registry i) (registry j) ∧
    let h:=(A*H).trace
    let T:=tiltedCov G A 1
    let V:=tiltedCov G A (-t)
    h-(τ*centralCoeff G T+B*biasCoeff G T (registry i))=1 ∧
    -t*h-sSup ((fun b=>τ*centralCoeff G V+b*biasCoeff G V (registry j)) '' Ici 0)=1 ∧
    ∀ D E₀ : ℝ, ∃ C>0, ∃ L₀>0, ∀ L≥L₀, ∀ d : ℕ, |(d:ℝ)-τ*L|≤D → ∀ N>0, ∀ θ : E (Fin d),
    (∀ u : Fin d→ℝ, L*B-N*GaussianNorm.normSq u≤E₀ →
      ((MultiFace.original (N⁻¹ • Γ) (θ,rankMeans u (registry i))).map (studyScore N A)).real
        (Ioi (L*h))≤C/√L*exp (-L)) ∧
    (∀ u : Fin d→ℝ, ((MultiFace.original (N⁻¹ • Γ) (θ,rankMeans u (registry j))).map (studyScore N A)).real
        (Iic (L*h))≤C/√L*exp (-L)) := by
  obtain ⟨c,hc,hb⟩:=registryContact (studyCov_posDef hΓ) hτ i j hij
  obtain ⟨A,hA,hsc⟩:=symmetric_normal c.score
  have hn:= (contact_domain c 0 hτ (studyCov_posDef hΓ) hA hsc).1
  have he:=tangent_equalities c 0 hτ (studyCov_posDef hΓ) hA hsc
  have ht:=study_contact_errors c 0 hτ hΓ hA hsc
  dsimp only at *
  rw [← hb]
  refine ⟨c.bias_pos,c.point,A,c.ratio,c.ratio_pos,c.point_mem,hA,hn,hc,?_⟩
  rw [← hsc _ c.point_mem]
  exact ⟨he.1,he.2,ht⟩

/-- One selector works for both labels. The last term controls the probability
spent identifying the label, in addition to the coverage and width errors of
the original candidate reports. -/
theorem paper_contact_selection {Γ : MultiFace.Full (Fin 2)} (hΓ : Γ.PosDef) {τ : ℝ} (hτ : 0<τ) :
    ∃ h k : ℝ, ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ B.IsSymm ∧ ∀ D E₀ : ℝ,
    ∃ C>0, ∃ L₀>0, ∀ L≥L₀, ∀ d : ℕ, |(d:ℝ)-τ*L|≤D → ∀ N>0, ∀ θ : E (Fin d),
    ∀ (u : Fin d→ℝ) (r : ℝ) (base one two : MultiFace.Data (Fin d) (Fin 2)→Report (E (Fin d))),
    let out:=studySelection N L h k A B base one two
    let P:=MultiFace.original (N⁻¹ • Γ) (θ,rankMeans u (registry 0))
    let Q:=MultiFace.original (N⁻¹ • Γ) (θ,rankMeans u (registry 1))
    (L*squaredContact τ (studyCov Γ) 0 1-N*GaussianNorm.normSq u≤E₀ → jointError P θ r out≤
      P.real {x | θ∉(base x).region}+jointError P θ r one+C/√L*exp (-L)) ∧
    (L*squaredContact τ (studyCov Γ) 1 0-N*GaussianNorm.normSq u≤E₀ → jointError Q θ r out≤
      Q.real {x | θ∉(base x).region}+jointError Q θ r two+C/√L*exp (-L)) := by
  obtain ⟨c,_,hb⟩:=registryContact (studyCov_posDef hΓ) hτ 0 1 (by decide)
  obtain ⟨v,_,hv⟩:=registryContact (studyCov_posDef hΓ) hτ 1 0 (by decide)
  refine ⟨c.score c.point,v.score v.point,?_⟩
  rw [← hb,← hv]
  exact gaussian_selection c v 0 hτ hΓ

end
end ConfidenceBalls.Contact
