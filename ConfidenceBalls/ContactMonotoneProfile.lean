module

public import ConfidenceBalls.ContactMonotoneFloor
public import ConfidenceBalls.ContactMonotoneActive
public import ConfidenceBalls.ContactMonotoneCenter

/-! Shape of the worked mixed program throughout the overlap region. -/

@[expose] public section

namespace ConfidenceBalls.Contact.Peak.Upper

open Matrix Real Set
open scoped Matrix Topology

noncomputable section

theorem shell_optimum (f : Bool) {B : ℝ} (hb : 0≤B) (htop : B<(Diagnostic.contact f)^2) :
    ∃ (S V : M3) (q : ℝ), Fits f B S V ∧ q∈Icc (0:ℝ) 1 ∧ pairValue S V q=shellValue f B := by
  obtain ⟨S,V,h,_⟩ := line_witness f hb htop
  obtain ⟨S',V',q,hs,hv,same,hn,hq,eqn⟩ := (compact_shell f hb).sSup_mem
    ⟨_,fits_mem (q:=1/2) hb h (by constructor <;> norm_num)⟩
  exact ⟨S',V',q,⟨hs,hv,same,(allowed_iff f ((closedFacePositive hs).submatrix (Fin.succ_injective 2)) hb).mpr hn⟩,hq,eqn.symm⟩

theorem free_fixed_optimum {S V : M3} (hs : closedFace true S) (hv : closedFace false V)
    (same : diagnostic S=diagnostic V) {q : ℝ} (hq : q∈Icc (0:ℝ) 1) :
    ∃ A C,closedFace true A ∧ closedFace false C ∧ diagnostic A=diagnostic C ∧ bestAt q A C := by
  let Z := candidates∩{z : Candidate | z.2.2=q}
  have hk : IsCompact Z := compact_candidates.inter_right (isClosed_eq continuous_snd.snd continuous_const)
  obtain ⟨⟨A,C,u⟩,⟨⟨ha,hc,he,_⟩,rfl⟩,hm⟩ := hk.exists_isMaxOn
    (show Z.Nonempty from ⟨(S,V,q),⟨hs,hv,same,hq⟩,rfl⟩) (continuous_objective.mono inter_subset_left)
  refine ⟨A,C,ha,hc,he,?_⟩
  intro S' V' hs' hv' he'
  exact isMaxOn_iff.mp hm (S',V',u) ⟨⟨hs',hv',he',hq⟩,rfl⟩

private theorem mix_between {B C T : ℝ} (h : C∈uIcc B T) : ∃ t∈Icc (0:ℝ) 1,(1-t)*B+t*T=C := by
  rcases mem_uIcc.mp h with h|h
  · exact mix_numbers h
  · obtain ⟨s,hs,eqn⟩ := mix_numbers h
    exact ⟨1-s,⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩,by linarith only [eqn]⟩

theorem towards_center (f : Bool) {B C : ℝ} (hb : 0≤B) (htop : B<(Diagnostic.contact f)^2)
    (hc : C∈uIcc B ((centralLength f)^2)) : shellValue f B≤shellValue f C := by
  obtain ⟨S,V,q,h,hq,eqn⟩ := shell_optimum f hb htop
  have large : 0.98≤pairValue S V q := by
    rw [eqn]
    have hline := shell_above_line f hb htop
    have : 0≤(1.28-0.98)*B/(Diagnostic.contact f)^2 := by positivity
    linarith only [this,hline]
  have opt (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : pairValue S V u≤pairValue S V q := by
    rw [eqn]
    exact le_csSup (mixed_bounded _) (fits_mem hb h hu)
  have active := active_weight h.1 h.2.1 h.2.2.1 hq large opt
  obtain ⟨A,T,ha,ht,he,hmax⟩ := free_fixed_optimum h.1 h.2.1 h.2.2.1 hq
  have hfit : Fits f ((centralLength f)^2) A T :=
    ⟨ha,ht,he,(allowed_iff f ((closedFacePositive ha).submatrix (Fin.succ_injective 2)) (sq_nonneg _)).mpr (central_at_each_weight ha ht he active hmax f).le⟩
  obtain ⟨s,hs,heq⟩ := mix_between hc
  have hmixture := blend_fits h hfit hs
  rw [heq] at hmixture
  have hc' : 0≤C := by rw [←heq];exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hb) (mul_nonneg hs.1 (sq_nonneg _))
  have hl := blend_value (T:=V) (W:=T) h.1 ha q hs
  have better := mul_le_mul_of_nonneg_left (hmax S V h.1 h.2.1 h.2.2.1) hs.1
  rw [←eqn]
  refine le_trans ?_ (le_csSup (mixed_bounded _) (fits_mem hc' hmixture hq))
  linarith only [hl,better]

theorem center_before_contact (f : Bool) : 0≤centralLength f ∧ centralLength f<Diagnostic.contact f := by
  have h := (Diagnostic.near_below_contact f).2
  cases f <;> norm_num [centralLength,Diagnostic.nearLength] at h ⊢ <;> linarith

theorem precontact_monotonic (f : Bool) :
    MonotoneOn (fun c : ℝ=>shellValue f (c^2)) (Icc 0 (centralLength f)) ∧
    AntitoneOn (fun c : ℝ=>shellValue f (c^2)) (Ico (centralLength f) (Diagnostic.contact f)) := by
  obtain ⟨h0,ht⟩ := center_before_contact f
  constructor
  · intro x hx y hy hxy
    exact towards_center f (sq_nonneg x) ((sq_lt_sq₀ hx.1 (h0.trans ht.le)).mpr (hx.2.trans_lt ht))
      (mem_uIcc_of_le ((sq_le_sq₀ hx.1 hy.1).mpr hxy) ((sq_le_sq₀ hy.1 h0).mpr hy.2))
  · intro x hx y hy hxy
    exact towards_center f (sq_nonneg y) ((sq_lt_sq₀ (h0.trans hy.1) (h0.trans ht.le)).mpr hy.2)
      (mem_uIcc_of_ge ((sq_le_sq₀ h0 (h0.trans hx.1)).mpr hx.1) ((sq_le_sq₀ (h0.trans hx.1) (h0.trans hy.1)).mpr hxy))

end
end ConfidenceBalls.Contact.Peak.Upper
