module

public import ConfidenceBalls.ContactMonotoneBox

/-! Every free optimum at every weight in the active range accepts
the common strictly interior length on its label. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Diagnostic

open Matrix Real Set Peak.Upper
open scoped Matrix Topology

noncomputable section

def broadCorner (v : Flags) : Sym :=
  ⟨if v.1 then 305/100 else 285/100,if v.2.1 then -80/100 else -100/100,if v.2.2 then 344/100 else 316/100⟩

private theorem broad_plane_max {H : Sym} (h : BroadBox H.mat) (W : Sym) (f : Bool) (B : ℝ) :
    ∃v : Flags,plane W H f B≤plane W (broadCorner v) f B := by
  obtain ⟨ha,hb,hd⟩ := h
  let x := precision.a-W.a
  let y := 2*(precision.b-W.b)
  let z := precision.d-W.d
  let v : Flags := (decide (0≤x),decide (0≤y),decide (0≤z))
  have side (k a t b : ℝ) (low : a≤t) (high : t≤b):
      k*t≤k*(if decide (0≤k) then b else a) := by
    by_cases hk : 0≤k
    · simpa [hk] using mul_le_mul_of_nonneg_left high hk
    · simpa [hk] using mul_le_mul_of_nonpos_left low (le_of_not_ge hk)
  have he : x*H.a+y*H.b+z*H.d≤x*(broadCorner v).a+y*(broadCorner v).b+z*(broadCorner v).d :=
    add_le_add (add_le_add (side x _ _ _ ha.1 ha.2) (side y _ _ _ hb.1 hb.2)) (side z _ _ _ hd.1 hd.2)
  exact ⟨v,by unfold plane pairing;dsimp [x,y,z] at he;linarith only [he]⟩

def wideRootCode (f : Bool) (v : Flags) : ℤ :=
  let data : Array ℤ := #[2834020316,2872952145,2764215001,2804133759,2876120567,2914480258,2807381259,2846683947,
    2819170923,2869434401,2749369014,2800908180,2851759224,2901448315,2782789825,2833710288]
  data[f.toNat*8+v.1.toNat*4+v.2.1.toNat*2+v.2.2.toNat]!

private theorem broad_pos (v : Flags) : (broadCorner v).Pos := by
  obtain ⟨a,b,c⟩ := v;cases a <;> cases b <;> cases c <;> constructor <;> norm_num [broadCorner,Sym.det]

private theorem broad_cost (v : Flags) (f : Bool) : nominal (broadCorner v) f ((centralLength f)^2)<1 := by
  let l := (wideRootCode f v:ℝ)/10^8
  let u := l+1/10^8
  apply cost_upper_from_root (broad_pos v) f (l := l) (u := u) (sq_nonneg _)
  obtain ⟨a,b,c⟩ := v
  cases a <;> cases b <;> cases c <;> cases f <;>
    norm_num [l,u,wideRootCode,broadCorner,centralLength,logLower,z,covariance,precision,colX,colY,colDiag,pairing,form,Sym.det]

theorem central_broad {H : Sym} (hp : H.Pos) (h : BroadBox H.mat) (f : Bool) : nominal H f ((centralLength f)^2)<1 := by
  obtain ⟨W,hw,he⟩ := nominal_tangent hp f (sq_nonneg (centralLength f))
  obtain ⟨v,hv⟩ := broad_plane_max h W f ((centralLength f)^2)
  rw [←he]
  exact (hv.trans (directionalSupport (broad_pos v) hw f (sq_nonneg _))).trans_lt (broad_cost v f)

end
end ConfidenceBalls.Contact.Diagnostic

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set
open scoped Matrix Topology

theorem central_at_each_weight {S V : M3} (hs : closedFace true S) (hv : closedFace false V)
    (same : diagnostic S=diagnostic V) {q : ℝ} (hq : q∈Icc (30/100 : ℝ) (62/100))
    (best : bestAt q S V) (f : Bool) : nominalCost (diagnostic S) (Diagnostic.coord f) ((centralLength f)^2)<1 := by
  have hh := best_box hs hv same hq best
  obtain ⟨H,hp,he⟩ := Diagnostic.matrixCoversAll ((closedFacePositive hs).submatrix (Fin.succ_injective 2))
  change H.mat=diagnostic S at he
  rw [←he] at hh ⊢
  rw [←Diagnostic.nominalAgrees]
  exact Diagnostic.central_broad hp hh f

end ConfidenceBalls.Contact.Peak.Upper
