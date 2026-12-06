module

public import ConfidenceBalls.ContactPlateauBox
public import ConfidenceBalls.ContactPlateauPlanes

/-! Reduction of the whole attained diagnostic box to eight corners.
The same representation treats both endpoints of the bias interval. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Diagnostic

open Matrix Real Set
open scoped Matrix

noncomputable section

abbrev Flags := Bool×Bool×Bool

def corner (v : Flags) : Sym :=
  ⟨if v.1 then 2958333/1000000 else 2933814/1000000,if v.2.1 then -901094/1000000 else -924374/1000000,if v.2.2 then 3334844/1000000 else 3303556/1000000⟩

def innerLength (f right : Bool) : ℝ :=
  if f then (if right then 2.9830 else 2.4816) else (if right then 2.8092 else 2.2513)

def outerLength (f right : Bool) : ℝ :=
  if f then (if right then 3.0002 else 2.4516) else (if right then 2.8235 else 2.2247)

private theorem max_or_min (k a x b : ℝ) (ha : a≤x) (hb : x≤b) :
    k*x≤k*(if decide (0≤k) then b else a) := by
  by_cases hk : 0≤k
  · simpa [hk] using mul_le_mul_of_nonneg_left hb hk
  · simpa [hk] using mul_le_mul_of_nonpos_left ha (le_of_not_ge hk)

theorem corner_max {H : Sym} (h : Peak.Upper.PeakBox H.mat) (x y z : ℝ) :
    ∃v : Flags,x*H.a+y*H.b+z*H.d≤x*(corner v).a+y*(corner v).b+z*(corner v).d := by
  obtain ⟨ha,hb,hd⟩ := h
  let v : Flags := (decide (0≤x),decide (0≤y),decide (0≤z))
  exact ⟨v,add_le_add (add_le_add (max_or_min x _ _ _ ha.1 ha.2) (max_or_min y _ _ _ hb.1 hb.2)) (max_or_min z _ _ _ hd.1 hd.2)⟩

theorem corner_min {H : Sym} (h : Peak.Upper.PeakBox H.mat) (x y z : ℝ) :
    ∃v : Flags,x*(corner v).a+y*(corner v).b+z*(corner v).d≤x*H.a+y*H.b+z*H.d := by
  obtain ⟨v,hv⟩ := corner_max h (-x) (-y) (-z)
  exact ⟨v,by linarith only [hv]⟩

theorem corner_pos (v : Flags) : (corner v).Pos := by
  obtain ⟨a,b,c⟩ := v
  cases a <;> cases b <;> cases c <;> constructor <;> norm_num [corner,Sym.det]

theorem plane_max {H : Sym} (h : Peak.Upper.PeakBox H.mat) (W : Sym) (f : Bool) (B : ℝ) :
    ∃v : Flags,plane W H f B≤plane W (corner v) f B := by
  obtain ⟨v,hv⟩ := corner_max h (precision.a-W.a) (2*(precision.b-W.b)) (precision.d-W.d)
  exact ⟨v,by unfold plane pairing;linarith only [hv]⟩

theorem plane_min {H : Sym} (h : Peak.Upper.PeakBox H.mat) (W : Sym) (f : Bool) (B : ℝ) :
    ∃v : Flags,plane W (corner v) f B≤plane W H f B := by
  obtain ⟨v,hv⟩ := corner_min h (precision.a-W.a) (2*(precision.b-W.b)) (precision.d-W.d)
  exact ⟨v,by unfold plane pairing;linarith only [hv]⟩

theorem between_corners {H : Sym} (h : Peak.Upper.PeakBox H.mat) (hH : H.Pos) (f : Bool) {B : ℝ}
    (hB : B∈Icc ((innerLength f false)^2) ((innerLength f true)^2))
    (hcost : ∀v side,nominal (corner v) f ((innerLength f side)^2)<1) : nominal H f B<1 := by
  obtain ⟨W,hW,he⟩ := nominal_tangent hH f ((sq_nonneg _).trans hB.1)
  obtain ⟨v,hv⟩ := plane_max h W f B
  let side := decide (0≤slope W f)
  have hB' := max_or_min (slope W f) _ _ _ hB.1 hB.2
  have hs : B*slope W f≤(innerLength f side)^2*slope W f := by
    by_cases hr : 0≤slope W f <;> simpa [side,hr,mul_comm] using hB'
  have hc := directionalSupport (corner_pos v) hW f (sq_nonneg (innerLength f side))
  change plane W (corner v) f ((innerLength f side)^2)≤_ at hc
  rw [←he]
  apply hv.trans_lt
  exact (le_trans (by unfold plane;linarith only [hs]) hc).trans_lt (hcost v side)

end
end ConfidenceBalls.Contact.Diagnostic
