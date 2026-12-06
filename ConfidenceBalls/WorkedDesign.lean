module

public import ConfidenceBalls.ContactPeakUpper
public import ConfidenceBalls.GaussianRevealedGLS

/-! Identification of the worked covariance in the certified rational
matrices and in the original three-study experiment. -/

@[expose] public section

namespace ConfidenceBalls.Worked

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection MultiFace Contact

noncomputable section

def index : Option (Fin 2)≃Fin 3:=(finSuccEquiv 2).symm
def numbered (S : Peak.M3) : Full (Fin 2):=S.submatrix index index
def unnumbered (S : Full (Fin 2)) : Peak.M3:=S.submatrix index.symm index.symm
def study:=numbered Peak.studyCovariance
def noise:=numbered Peak.G

@[simp] theorem index_none : index none=0:=finSuccEquiv_symm_none
@[simp] theorem index_some (j : Fin 2) : index (some j)=j.succ:=finSuccEquiv_symm_some j

theorem numbered_surj (S : Full (Fin 2)) : numbered (unnumbered S)=S:=by ext i j;simp [numbered,unnumbered]

theorem number_mul (S T : Peak.M3) : numbered S*numbered T=numbered (S*T):=
  Matrix.submatrix_mul_equiv S T index index index

theorem original_covariance : diffCov study=noise := by
  have he : delta (Fin 2)=numbered Peak.anchorDifferencesᵀ:=by
    ext x y
    cases x with
    | none=>cases y with
      | none=>rfl
      | some j=>fin_cases j <;> rfl
    | some i=>cases y with
      | none=>fin_cases i <;> rfl
      | some j=>fin_cases i <;> fin_cases j <;> rfl
  change delta (Fin 2)*numbered Peak.studyCovariance*(delta (Fin 2))ᵀ=numbered Peak.G
  rw [he,show (numbered Peak.anchorDifferencesᵀ)ᵀ=numbered Peak.anchorDifferences from rfl,number_mul,number_mul,Peak.designCovariance]

theorem study_pos : study.PosDef:=Peak.designPositive.1.submatrix index.injective
theorem noise_pos : noise.PosDef:=Peak.designPositive.2.submatrix index.injective

theorem numbered_diag (S : Peak.M3) : MultiFace.diag (numbered S)=Peak.diagnostic S:=by
  ext i j;change S (index (some i)) (index (some j))=S i.succ j.succ;rw [index_some,index_some]

theorem numbered_point {S : Peak.M3} (h : S.IsSymm) : pt (numbered S)=Peak.anchor S:=by
  apply Prod.ext
  · rfl
  · funext i;change S (index (some i)) (index none)=S 0 i.succ
    rw [index_some,index_none];exact congrFun (congrFun h 0) i.succ

def reliable (f : Bool) : freeFace (Diagnostic.coord f):=
  ⟨Diagnostic.coord (!f),Finset.mem_erase.mpr ⟨by cases f <;> decide,Finset.mem_univ _⟩⟩

theorem reliable_unique {f : Bool} (k : freeFace (Diagnostic.coord f)) : k=reliable f := by
  have hh:= (Finset.mem_erase.mp k.2).1
  apply Subtype.ext
  obtain ⟨x,hx⟩:=k;change x≠Diagnostic.coord f at hh
  cases f <;> fin_cases x <;> first | rfl | exact False.elim (hh rfl)

def cleanIndex (f : Bool) : Option (freeFace (Diagnostic.coord f))≃Fin 2 where
  toFun x:=x.elim 0 (fun _=>1)
  invFun j:=if j=0 then none else some (reliable f)
  left_inv x:=by cases x with
                 | none=>rfl
                 | some k=>rw [reliable_unique k];rfl
  right_inv j:=by fin_cases j <;> rfl

theorem clean_submatrix (S : Peak.M3) (f : Bool) :
    design (numbered S) (freeFace (Diagnostic.coord f))=
      (Peak.clean (Peak.Upper.label f) S).submatrix (cleanIndex f) (cleanIndex f) := by
  ext x y
  cases x with
  | none=>cases y with
    | none=>rfl
    | some k=>rw [reliable_unique k];cases f <;> rfl
  | some j=>rw [reliable_unique j];cases y with
    | none=>cases f <;> rfl
    | some k=>rw [reliable_unique k];cases f <;> rfl

end
end ConfidenceBalls.Worked
