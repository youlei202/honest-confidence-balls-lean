module

public import ConfidenceBalls.Gram

/-! Exact optimization of the high-dimensional variational constant for the
independent studies in Figure 2. The two auxiliary weights vary independently. -/

@[expose] public section

namespace ConfidenceBalls.Directional

noncomputable section

def singleLoss (p w : ℝ) : ℝ := (1-w)^2+(1+p)*w^2
def singleValue (p : ℝ) := (1+p)/(2+p)

theorem one_study {p : ℝ} (hp : 0 ≤ p) :
    IsLeast (Set.range (singleLoss p)) (singleValue p) := by
  have hd : 0 < 2+p := by linarith
  have he (w : ℝ) : singleLoss p w = singleValue p + (2+p)*(w-1/(2+p))^2 := by
    unfold singleLoss singleValue
    field_simp [hd.ne']
    ring
  exact ⟨⟨1/(2+p),by simp [he]⟩,fun _ ⟨w,hw⟩ => hw ▸ (he w ▸ le_add_of_nonneg_right (by positivity))⟩

def twoLoss (p h u v : ℝ) : ℝ := (1-u-v)^2+(1+p)*(u^2+v^2)+2*p*h*u*v
def twoValue (p h : ℝ) : ℝ := (1+p*(1+h))/(3+p*(1+h))

theorem directional_gap {p h : ℝ} (hp : 0 ≤ p) (hh : -1 ≤ h) (u v : ℝ) :
    let k := 3+p*(1+h)
    twoLoss p h u v = twoValue p h + k/2*(u+v-2/k)^2 + (1+p*(1-h))/2*(u-v)^2 := by
  have hd : 0 < 3+p*(1+h) := by linarith [mul_nonneg hp (show 0 ≤ 1+h by linarith)]
  dsimp only
  unfold twoLoss twoValue
  field_simp [hd.ne']
  ring

theorem two_studies {p h : ℝ} (hp : 0 ≤ p) (hlo : -1 ≤ h) (hhi : h ≤ 1) :
    IsLeast (Set.range (fun w : ℝ × ℝ => twoLoss p h w.1 w.2)) (twoValue p h) := by
  let k := 3+p*(1+h)
  have hk : 0 < k := by dsimp [k]; linarith [mul_nonneg hp (show 0 ≤ 1+h by linarith)]
  have he : 0 ≤ 1+p*(1-h) := by linarith [mul_nonneg hp (sub_nonneg.mpr hhi)]
  constructor
  · refine ⟨(1/k,1/k),?_⟩
    change twoLoss p h (1/k) (1/k) = twoValue p h
    rw [directional_gap hp hlo]
    change _ + k/2*(1/k+1/k-2/k)^2 + _*(1/k-1/k)^2 = _
    have hz : 1/k+1/k-2/k=0 := by ring
    rw [hz, sub_self]
    ring
  · rintro _ ⟨⟨u,v⟩,rfl⟩
    change twoValue p h ≤ twoLoss p h u v
    rw [directional_gap hp hlo]
    change _ ≤ _ + k/2*(u+v-2/k)^2 + (1+p*(1-h))/2*(u-v)^2
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem cancellation (p : ℝ) : twoValue p (-1) = 1/3 := by simp [twoValue]

theorem figure_two : twoValue 2 1 = 5/7 ∧ twoValue 2 0 = 3/5 ∧ twoValue 2 (-1) = 1/3 := by
  norm_num [twoValue]

end
end ConfidenceBalls.Directional
