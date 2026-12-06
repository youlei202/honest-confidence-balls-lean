module

public import ConfidenceBalls.ContactPeakUpperData

/-! Six signed diagnostic perturbations on the surviving weight cell.
The inequalities and the rejection of the other 399 cells are decided
with integer arithmetic in the kernel. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

def retained : Fin 400 := 198
def perturbation : ℤ := 6000000

def intervalEdge : Fin 6 → ℤ := ![2933814,2958333,-924374,-901094,3303556,3334844]
def perturbSign (a : Fin 6) : ℤ := if a.val%2=0 then -1 else 1

def perturbedRows : Array Row := #[
  ⟨451539117,428934511,988812862,1002247310,228992457,2879803,-203469461,25,313,145095409928,145150829132⟩,
  ⟨450841992,429558915,1010812956,1001946997,238800029,1781038,-204676038,25,171,156856786579,157400369747⟩,
  ⟨451269062,429179499,1005499438,1007801504,235266615,810037,-205217160,25,126,144271098651,144579120842⟩,
  ⟨451108439,429323675,994099100,996410597,232513297,3848957,-202935811,25,131,157842155252,158105045361⟩,
  ⟨450632202,429756106,999919000,989982585,233086813,1763677,-205354296,25,118,143857921298,144435963959⟩,
  ⟨451736820,428760242,999648458,1014295808,234686515,2897544,-202821640,25,183,158132859101,158071802657⟩]

/-- The extra diagonal perturbation is allocated to the second face.
The off-diagonal entry carries one half, since the trace pairs it twice. -/
def perturbedRow (a : Fin 6) (first : Bool) : Row :=
  let r := perturbedRows[a.val]!
  let e := perturbSign a*perturbation
  if first then r else {r with
    k₁ := r.k₁-(if a.val/2=0 then e else 0)
    k₂ := r.k₂-(if a.val/2=1 then e/2 else 0)
    k₃ := r.k₃-(if a.val/2=2 then e else 0)}

def singleCapCode (r : Row) (f : Bool) : ℤ :=
  multiplier r f*(2*logDen+logCode r f)+30*logDen*shift r f

set_option maxHeartbeats 0 in
theorem allOtherCells : ∀ i : Fin 400, i≠retained →
    capCode rows[i.val]!*640000+19*den*2*logDen ≤ 2153172433*2*logDen*640000 := by decide +kernel

set_option maxHeartbeats 0 in
theorem perturbationValid : ∀ a : Fin 6,∀f : Bool, FaceValid retained (perturbedRow a f) f := by decide +kernel

set_option maxHeartbeats 0 in
theorem perturbationCaps : ∀ a : Fin 6,
    let g := singleCapCode (perturbedRow a true) true + singleCapCode (perturbedRow a false) false
    (g*640000+19*den*2*logDen-2153172433*2*logDen*640000)*1000000 ≤
      perturbSign a*perturbation*intervalEdge a*2*logDen*640000 := by decide +kernel

end ConfidenceBalls.Contact.Peak.Upper
