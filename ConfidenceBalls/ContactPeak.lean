module

public import ConfidenceBalls.Fiber
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-!
# A primal certificate for the mixed peak in the three-study example

Entries are the integers in the top-level `S` and `T` fields of
`code/label-bias-certificate.json`, with denominator one billion. The second
and third coordinates are differences from the trusted study. The verifications
use rational arithmetic and a two-term lower bound on the real logarithm.
-/

@[expose] public section

noncomputable section

namespace ConfidenceBalls.Contact.Peak

open Matrix Real Set
open scoped Matrix

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

def sym3 (a b c d e f : ℝ) : M3 := !![a,b,c; b,d,e; c,e,f]
def fromCertificate (a b c d e f : ℝ) : M3 :=
  sym3 (a/10^9) (b/10^9) (c/10^9) (d/10^9) (e/10^9) (f/10^9)

def studyCovariance := sym3 1 (1/20) 0 (1/8) (1/40) (1/5)
def anchorDifferences : M3 := !![1,-1,-1; 0,1,0; 0,0,1]
def G := sym3 1 (-19/20) (-1) (41/40) (39/40) (6/5)
def precision := sym3 (2235/191) (1320/191) (790/191) (1600/191) (-200/191) (980/191)
def S₁ := fromCertificate 3037799121 (-2921836039) 1039892498 2946233495 (-912798052) 3319157255
def S₂ := fromCertificate 2984502675 1017313526 (-3035146643) 2946233495 (-912798052) 3319157255
def T₁ := fromCertificate 1103236390 (-1089373842) (-1017184287) 1210483144 1035712236 1131803249
def T₂ := fromCertificate 1046410520 (-941214826) (-1110731670) 967049482 1031908860 1408322744
def unitAnchor := sym3 1 0 0 0 0 0
def p : ℝ := 496/1000
def mixture : M3 := p • S₁ + (1-p) • S₂
def certifiedLevel : ℝ := 2153172433 / 10^9
def marginLevel : ℝ := 2153173 / 10^6

def diagnostic (S : M3) : M2 := S.submatrix Fin.succ Fin.succ
def anchor (S : M3) : Fiber.Point (Fin 2) := (S 0 0, fun i ↦ S 0 i.succ)
def clean (i : Fin 3) (S : M3) : M2 := !![S 0 0,S 0 i;S i 0,S i i]

/-- At dimension-to-log ratio one, exhibit a central matrix and pay the
central Wishart cost plus the quadratic penalty on the clean block. -/
noncomputable def faceCost (i : Fin 3) (S T : M3) : ℝ :=
  ((G⁻¹ * T).trace - 3 - log (T.det / G.det)) / 2 +
    (((clean i G)⁻¹ * clean i (S-T)).trace) / 2

def strictlyFaceFeasible (i : Fin 3) (S : M3) : Prop :=
  ∃ T : M3, T.PosDef ∧ (S-T).PosDef ∧ faceCost i S T < 1

/-- Sylvester's three leading minors, proved by a fraction-free completion of squares. -/
theorem pdThree (M : M3) (hs : M.IsSymm) (ha : 0 < M 0 0)
    (hd : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) (hf : 0 < M.det) : M.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 hs)
  intro w hw
  have swap (i j : Fin 3) : M j i = M i j := congrFun (congrFun hs i) j
  let a := M 0 0
  let b := M 0 1
  let c := M 0 2
  let e := M 1 2
  let D := a*M 1 1 - b^2
  have hD : 0 < D := hd
  have hA : 0 < a := ha
  have identity :
      a * D * (star w ⬝ᵥ (M *ᵥ w)) =
        D * (a*w 0 + b*w 1 + c*w 2)^2 +
        (D*w 1 + (a*e-b*c)*w 2)^2 + (a*M.det)*(w 2)^2 := by
    simp [a,b,c,e,D, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.det_fin_three,
      swap 0 1, swap 0 2, swap 1 2]
    ring
  by_contra! h
  have nonpos := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hA.le hD.le) h
  rw [identity] at nonpos
  have two : w 2 = 0 := by
    by_contra hn
    nlinarith only [nonpos, mul_pos (mul_pos hA hf) (sq_pos_of_ne_zero hn),
      mul_nonneg hD.le (sq_nonneg (a*w 0+b*w 1+c*w 2)),
      sq_nonneg (D*w 1+(a*e-b*c)*w 2)]
  simp [two] at nonpos
  have one : w 1 = 0 := by
    by_contra hn
    nlinarith only [nonpos, sq_pos_of_ne_zero (mul_ne_zero hD.ne' hn),
      mul_nonneg hD.le (sq_nonneg (a*w 0+b*w 1))]
  simp [one] at nonpos
  have zero : w 0 = 0 := by
    by_contra hn
    exact (not_lt_of_ge nonpos) (mul_pos hD (sq_pos_of_ne_zero (mul_ne_zero hA.ne' hn)))
  apply hw
  funext i
  fin_cases i <;> assumption

private theorem logCubic {r : ℝ} (hr : 1 ≤ r) :
    let z := (r-1)/(r+1)
    2 * (z + z^3/3) ≤ log r := by
  let z := (r-1)/(r+1)
  have hden : 0 < r+1 := by linarith
  have hz : 0 ≤ z := div_nonneg (by linarith) hden.le
  have hz' : z < 1 := (div_lt_one hden).2 (by linarith)
  have he : (1+z)/(1-z) = r := by
    apply (div_eq_iff (by linarith : 1-z ≠ 0)).2
    dsimp [z]
    field_simp
    ring
  have h := sum_range_le_log_div hz hz' 2
  rw [he] at h
  norm_num [Finset.sum_range_succ] at h
  change 2*(z+z^3/3) ≤ log r
  linarith

/-- The covariance used in the optimization is exactly the change of coordinates
of the paper's original three-study design. -/
theorem designCovariance : anchorDifferencesᵀ * studyCovariance * anchorDifferences = G := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [anchorDifferences,studyCovariance,G,sym3,
    Matrix.mul_apply,Fin.sum_univ_three]

theorem precision_eq : G⁻¹ = precision := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [G,precision,sym3,Matrix.mul_apply,Fin.sum_univ_three]

theorem clean1_inv : (clean 1 G)⁻¹ = !![410/49,380/49;380/49,400/49] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply] <;> norm_num [clean,G,sym3,Fin.sum_univ_two]

theorem clean2_inv : (clean 2 G)⁻¹ = !![6,5;5,5] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply] <;> norm_num [clean,G,sym3,Fin.sum_univ_two]

theorem traceTwo (A B : M2) : (A*B).trace =
    A 0 0*B 0 0 + A 0 1*B 1 0 + (A 1 0*B 0 1 + A 1 1*B 1 1) := by
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]

private theorem face1_cost : faceCost 1 S₁ T₁ < 1 := by
  rw [faceCost,precision_eq,clean1_inv,traceTwo]
  norm_num [S₁,T₁,G,precision,clean,sym3,fromCertificate,Matrix.trace,Matrix.mul_apply,
    Fin.sum_univ_three,Fin.sum_univ_two,Matrix.det_fin_three]
  have h := logCubic (r := 6940723809147073929958229 / 5968750000000000000000000) (by norm_num)
  norm_num at h
  linarith

private theorem face2_cost : faceCost 2 S₂ T₂ < 1 := by
  rw [faceCost,precision_eq,clean2_inv,traceTwo]
  norm_num [S₂,T₂,G,precision,clean,sym3,fromCertificate,Matrix.trace,Matrix.mul_apply,
    Fin.sum_univ_three,Fin.sum_univ_two,Matrix.det_fin_three]
  have h := logCubic (r := 3471974798798246336952427 / 2984375000000000000000000) (by norm_num)
  norm_num at h
  linarith

/-- The selected block really is the principal block on the trusted coordinate and `i`. -/
theorem clean_is_principal (i : Fin 3) (S : M3) : clean i S = S.submatrix ![0,i] ![0,i] := by
  ext j k
  fin_cases j <;> fin_cases k <;> rfl

local macro "check_cert_pd" : tactic => `(tactic|
  (apply pdThree
   · ext i j
     fin_cases i <;> fin_cases j <;>
       norm_num [S₁,S₂,T₁,T₂,mixture,p,unitAnchor,marginLevel,fromCertificate,G,studyCovariance,sym3,Matrix.transpose_apply]
   all_goals
     norm_num [S₁,S₂,T₁,T₂,mixture,p,unitAnchor,marginLevel,fromCertificate,G,studyCovariance,sym3,Matrix.det_fin_three]))

theorem designPositive : studyCovariance.PosDef ∧ G.PosDef := ⟨by check_cert_pd, by check_cert_pd⟩

theorem faceOneFeasible : strictlyFaceFeasible 1 S₁ :=
  ⟨T₁, by check_cert_pd, by check_cert_pd, face1_cost⟩

theorem faceTwoFeasible : strictlyFaceFeasible 2 S₂ :=
  ⟨T₂, by check_cert_pd, by check_cert_pd, face2_cost⟩

private theorem diagnostic_fromCertificate (a b c d e f : ℝ) :
    diagnostic (fromCertificate a b c d e f) = !![d/10^9,e/10^9;e/10^9,f/10^9] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sameDiagnostic : diagnostic S₁ = diagnostic S₂ := by
  rw [S₁, S₂, diagnostic_fromCertificate, diagnostic_fromCertificate]

private theorem positiveMixtureMargin : (mixture - marginLevel • unitAnchor).PosDef := by
  check_cert_pd

/-- The explicit mixture with probability 0.496 has this strict loss margin
for every affine center on the shared diagnostic. -/
theorem weightedLoss (w : Fin 2 → ℝ) :
    marginLevel < p * Fiber.loss (diagnostic S₁) (anchor S₁) w +
      (1-p) * Fiber.loss (diagnostic S₁) (anchor S₂) w := by
  let v : Fin 3 → ℝ := ![1,w 0,w 1]
  have hv : v ≠ 0 := by
    intro he
    have := congrFun he 0
    norm_num [v] at this
  have pos := Gram.loss_pos positiveMixtureMargin hv
  let l₁ := Fiber.loss (diagnostic S₁) (anchor S₁) w
  let l₂ := Fiber.loss (diagnostic S₁) (anchor S₂) w
  have eqn : Gram.loss (mixture-marginLevel • unitAnchor) v =
      p*l₁ + (1-p)*l₂ - marginLevel := by
    norm_num [v,l₁,l₂,Gram.loss,Fiber.loss,anchor,diagnostic,mixture,unitAnchor,marginLevel,p,
      S₁,S₂,fromCertificate,sym3,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_two]
    ring
  rw [eqn] at pos
  change marginLevel < p*l₁+(1-p)*l₂
  linarith

/-- At the shared diagnostic one center is used for both possible full Grams. -/
theorem commonCenterLoss (w : Fin 2 → ℝ) :
    marginLevel < max (Fiber.loss (diagnostic S₁) (anchor S₁) w)
      (Fiber.loss (diagnostic S₁) (anchor S₂) w) := by
  let l₁ := Fiber.loss (diagnostic S₁) (anchor S₁) w
  let l₂ := Fiber.loss (diagnostic S₁) (anchor S₂) w
  have pos : marginLevel < p*l₁+(1-p)*l₂ := weightedLoss w
  have bound : p*l₁ + (1-p)*l₂ ≤ max l₁ l₂ := by
    calc
      _ ≤ p*max l₁ l₂ + (1-p)*max l₁ l₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num [p]))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num [p]))
      _ = _ := by ring
  change marginLevel < max l₁ l₂
  linarith

/-- A feasible certificate supplies a positive definite full Gram. -/
theorem feasiblePositive {i : Fin 3} {S : M3} (h : strictlyFaceFeasible i S) : S.PosDef := by
  obtain ⟨T,ht,hr,_⟩ := h
  simpa only [sub_add_cancel] using hr.add ht

/-- The minimized mixed quadratic loss (the Schur complement) also exceeds the
claimed peak lower bound. -/
theorem mixtureSchur :
    certifiedLevel < Fiber.value (diagnostic S₁) (p • anchor S₁ + (1-p) • anchor S₂) := by
  let H := diagnostic S₁
  let P := p • anchor S₁ + (1-p) • anchor S₂
  have hp : H.PosDef := (feasiblePositive faceOneFeasible).submatrix (Fin.succ_injective 2)
  let w := Fiber.center H P
  have h := weightedLoss w
  rw [← Fiber.loss_affine (diagnostic S₁) (anchor S₁) (anchor S₂) w
    (show p+(1-p)=1 by ring)] at h
  change marginLevel < Fiber.loss H P (Fiber.center H P) at h
  rw [Fiber.attains hp] at h
  exact (show certifiedLevel < marginLevel by norm_num [certifiedLevel, marginLevel]).trans h

/-- A strict lower bound on the infimum over all centers for this diagnostic. -/
theorem twoGramMinimax :
    certifiedLevel < sInf (Set.range fun w : Fin 2 → ℝ ↦
      max (Fiber.loss (diagnostic S₁) (anchor S₁) w) (Fiber.loss (diagnostic S₁) (anchor S₂) w)) := by
  apply lt_of_lt_of_le (b := marginLevel) (by norm_num [certifiedLevel,marginLevel])
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨w,rfl⟩
  exact (commonCenterLoss w).le

/-- The lower bound persists for any fiber containing both certified explanations. -/
theorem anyCommonFiber {F : Set (Fiber.Point (Fin 2))} (h₁ : anchor S₁ ∈ F) (h₂ : anchor S₂ ∈ F)
    {r : ℝ} (cover : ∃ w, ∀ P ∈ F, Fiber.loss (diagnostic S₁) P w ≤ r) : certifiedLevel < r := by
  obtain ⟨w,hw⟩ := cover
  exact (show certifiedLevel < marginLevel by norm_num [certifiedLevel,marginLevel]).trans
    ((commonCenterLoss w).trans_le (max_le (hw _ h₁) (hw _ h₂)))

/-- The angular term in the noncentral diagnostic cost at dimension ratio one. -/
def angularEnvelope (r : ℝ) : ℝ := sSup ((fun t : ℝ ↦ r*t + log (1-t^2)/2) '' Ioo (-1) 1)

def C := diagnostic G
def z (H : M2) (f : Fin 2) : ℝ := Gram.loss H (fun j ↦ C⁻¹ j f)

/-- `f` indexes the biased difference column and `B` is squared bias. -/
def nominalCost (H : M2) (f : Fin 2) (B : ℝ) : ℝ :=
  ((C⁻¹*H).trace - 2 - log (H.det/C.det) + B*C⁻¹ f f) / 2 -
    angularEnvelope (√(B*z H f))

theorem angle_le {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Ioo (-1:ℝ) 1) :
    r*t + log (1-t^2)/2 ≤ angularEnvelope r := by
  unfold angularEnvelope
  apply le_csSup ?_ (mem_image_of_mem (fun x : ℝ ↦ r*x+log (1-x^2)/2) ht)
  refine ⟨r, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hp : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.2 hx.2) (show 0 < 1+x by linarith [hx.1])]
  have hlog := log_nonpos hp.le (by nlinarith [sq_nonneg x] : 1-x^2 ≤ 1)
  nlinarith [mul_nonneg hr (sub_nonneg.2 hx.2.le)]

/-- Evaluating the angular supremum at one admissible direction certifies the
nominal rate. If the combined determinant exceeds one its log has the useful sign. -/
private theorem nominalUpper (H : M2) (f : Fin 2) (B t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1)
    (hd : 0 < H.det/C.det) (hproduct : 1 ≤ H.det/C.det * (1-t^2)) :
    nominalCost H f B ≤ ((C⁻¹*H).trace - 2 + B*C⁻¹ f f)/2 - √(B*z H f)*t := by
  have hp : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.2 ht.2) (show 0 < 1+t by linarith [ht.1])]
  have hlog := log_nonneg hproduct
  rw [log_mul hd.ne' hp.ne'] at hlog
  unfold nominalCost
  linarith [angle_le (sqrt_nonneg (B*z H f)) ht]

theorem diagPrecision : C⁻¹ = !![640/149,-520/149;-520/149,1640/447] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply] <;> norm_num [C,diagnostic,G,sym3,Fin.sum_univ_two]

private theorem diagData :
    (diagnostic S₁).det / C.det = 2981937332039420507/93125000000000000 ∧
    (C⁻¹ * diagnostic S₁).trace = 348702903271/11175000000 ∧
    z (diagnostic S₁) 1 = 6489926330923/62440312500 ∧
    z (diagnostic S₁) 0 = 1694897340447/13875625000 := by
  unfold z
  rw [diagPrecision,traceTwo]
  norm_num [Gram.loss,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    C,diagnostic,S₁,G,sym3,fromCertificate,Matrix.det_fin_two]

/-- At the same diagnostic both prescribed shells are strictly feasible,
respectively when the second and the first difference can be biased. -/
theorem nominalShells :
    nominalCost (diagnostic S₁) 1 ((273/100)^2) < 1 ∧
    nominalCost (diagnostic S₁) 0 ((253/100)^2) < 1 := by
  have ht : (491/500 : ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have hd : 0 < (diagnostic S₁).det/C.det := by rw [diagData.1]; norm_num
  have hp : 1 ≤ (diagnostic S₁).det/C.det*(1-(491/500 : ℝ)^2) := by rw [diagData.1]; norm_num
  constructor
  · apply (nominalUpper _ _ _ _ ht hd hp).trans_lt
    rw [diagData.2.1,diagData.2.2.1,diagPrecision]
    have hs : (2783/100 : ℝ) ≤ √((273/100)^2*(6489926330923/62440312500)) := by
      apply le_sqrt_of_sq_le; norm_num
    norm_num at hs ⊢
    linarith
  · apply (nominalUpper _ _ _ _ ht hd hp).trans_lt
    rw [diagData.2.1,diagData.2.2.2,diagPrecision]
    have hs : (2796/100 : ℝ) ≤ √((253/100)^2*(1694897340447/13875625000)) := by
      apply le_sqrt_of_sq_le; norm_num
    norm_num at hs ⊢
    linarith

/-- All constraints and the strict minimax lower bound hold for the same
two full explanations and the same observed diagnostic. -/
theorem peakWitness :
    strictlyFaceFeasible 1 S₁ ∧ strictlyFaceFeasible 2 S₂ ∧ diagnostic S₁ = diagnostic S₂ ∧
    nominalCost (diagnostic S₁) 1 ((273/100)^2) < 1 ∧
    nominalCost (diagnostic S₁) 0 ((253/100)^2) < 1 ∧
    (2153172433/10^9 : ℝ) < sInf (Set.range fun w : Fin 2 → ℝ ↦
      max (Fiber.loss (diagnostic S₁) (anchor S₁) w) (Fiber.loss (diagnostic S₁) (anchor S₂) w)) :=
  ⟨faceOneFeasible,faceTwoFeasible,sameDiagnostic,nominalShells.1,nominalShells.2,twoGramMinimax⟩

end ConfidenceBalls.Contact.Peak
