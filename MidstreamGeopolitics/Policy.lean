import MidstreamGeopolitics.Selection

namespace MidstreamGeopolitics

def loss (m r t k x : ℝ) := (x-t)^2 + k*pressure m r x

def Optimal (m r t k x : ℝ) := ∀ z : ℝ, loss m r t k x ≤ loss m r t k z

noncomputable def vertex (m t k : ℝ) := (t-k*m)/(1-k)

noncomputable def policy (m r t k : ℝ) := reply (m-r) (m+r) (vertex m t k)

variable {m r t k x z : ℝ}

theorem peaceful_target (hk : 0 ≤ k) (ht : pressure m r t = 0) :
    Optimal m r t k x ↔ x = t := by
  constructor
  · intro h
    have he := h t
    unfold loss at he
    rw [ht] at he
    nlinarith [mul_nonneg hk (show 0 ≤ pressure m r x from le_max_left _ _)]
  · rintro rfl z
    unfold loss
    rw [ht]
    nlinarith [mul_nonneg hk (show 0 ≤ pressure m r z from le_max_left _ _), sq_nonneg (z-x)]

theorem outer_dominance (ht : Band (m-r) (m+r) t) (k : ℝ)
    (hx : ¬ Band (m-r) (m+r) x) :
    ∃ z, Band (m-r) (m+r) z ∧ loss m r t k z < loss m r t k x := by
  obtain ⟨hl,hu⟩ := ht
  have hr : 0 ≤ r := by linarith
  unfold Band at hx
  by_cases h : m-r ≤ x
  · have hz : m+r < x := lt_of_not_ge (fun he => hx ⟨h,he⟩)
    refine ⟨m+r,⟨by linarith,le_rfl⟩,?_⟩
    unfold loss
    rw [(quiet_iff hr).mpr (.inr le_rfl), (quiet_iff hr).mpr (.inr hz.le)]
    nlinarith [mul_pos (sub_pos.mpr hz) (show 0 < x+(m+r)-2*t by linarith)]
  · have hz := lt_of_not_ge h
    refine ⟨m-r,⟨le_rfl,by linarith⟩,?_⟩
    unfold loss
    rw [(quiet_iff hr).mpr (.inl le_rfl), (quiet_iff hr).mpr (.inl hz.le)]
    nlinarith [mul_pos (sub_pos.mpr hz) (show 0 < 2*t-x-(m-r) by linarith)]

theorem restrict_optimum (ht : Band (m-r) (m+r) t) :
    Optimal m r t k x ↔ Band (m-r) (m+r) x ∧
      ∀ z, Band (m-r) (m+r) z → loss m r t k x ≤ loss m r t k z := by
  constructor
  · intro h
    refine ⟨?_,fun z _ => h z⟩
    by_contra hx
    obtain ⟨z,_,hz⟩ := outer_dominance ht k hx
    exact (not_lt.mpr (h z)) hz
  · rintro ⟨_,h⟩ z
    by_cases hz : Band (m-r) (m+r) z
    · exact h z hz
    obtain ⟨w,hw,hl⟩ := outer_dominance ht k hz
    exact (h w hw).trans hl.le

theorem loss_difference (hx : Band (m-r) (m+r) x) (hz : Band (m-r) (m+r) z)
    (t k : ℝ) :
    loss m r t k x - loss m r t k z = (x-z)*((1-k)*(x+z)-2*(t-k*m)) := by
  unfold loss
  rw [inside_formula hx,inside_formula hz]
  ring

theorem weak_regret (hk : k < 1) (hx : Band (m-r) (m+r) x) (t : ℝ) :
    (1-k)*(x-policy m r t k)^2 ≤ loss m r t k x - loss m r t k (policy m r t k) := by
  have hp : Band (m-r) (m+r) (policy m r t k) := closest_feasible (hx.1.trans hx.2) _
  have hv : (1-k)*vertex m t k = t-k*m := by
    unfold vertex
    exact mul_div_cancel₀ _ (sub_pos.mpr hk).ne'
  have hd := mul_le_mul_of_nonneg_left (distance_regret hx (vertex m t k)) (sub_pos.mpr hk).le
  rw [loss_difference hx hp]
  unfold policy
  nlinarith only [hd,congrArg (fun y => y*x) hv,
    congrArg (fun y => y*reply (m-r) (m+r) (vertex m t k)) hv]

theorem weak_optimum (hk : k < 1) (ht : Band (m-r) (m+r) t) :
    Optimal m r t k x ↔ x = policy m r t k := by
  have hp : Band (m-r) (m+r) (policy m r t k) := closest_feasible (ht.1.trans ht.2) _
  rw [restrict_optimum ht]
  constructor
  · rintro ⟨hx,h⟩
    by_contra he
    have hv := mul_pos (sub_pos.mpr hk) (sq_pos_of_ne_zero (sub_ne_zero.mpr he))
    linarith [weak_regret hk hx t,h _ hp]
  · rintro rfl
    refine ⟨hp,fun z hz => ?_⟩
    linarith [weak_regret hk hz t, mul_nonneg (sub_pos.mpr hk).le (sq_nonneg (z-policy m r t k))]

theorem weak_lower_iff (hk : k < 1) (hr : 0 < r) :
    policy m r t k = m-r ↔ t ≤ m-(1-k)*r := by
  unfold policy reply vertex
  rw [max_eq_left_iff,min_le_iff,or_iff_right (by linarith : ¬ m+r ≤ m-r),
    div_le_iff₀ (sub_pos.mpr hk)]
  constructor <;> intro h <;> linarith

theorem weak_upper_iff (hk : k < 1) (hr : 0 < r) :
    policy m r t k = m+r ↔ m+(1-k)*r ≤ t := by
  have hb : policy m r t k ≤ m+r :=
    (closest_feasible (show m-r ≤ m+r by linarith) _).2
  rw [le_antisymm_iff, and_iff_right hb]
  unfold policy reply vertex
  rw [le_max_iff,or_iff_right (by linarith : ¬ m+r ≤ m-r), le_min_iff,
    and_iff_right le_rfl, le_div_iff₀ (sub_pos.mpr hk)]
  constructor <;> intro h <;> linarith

theorem weak_exposure_iff (hk : k < 1) (hr : 0 < r) :
    0 < pressure m r (policy m r t k) ↔
      m-(1-k)*r < t ∧ t < m+(1-k)*r := by
  have hp : Band (m-r) (m+r) (policy m r t k) := closest_feasible (by linarith) _
  rw [active_iff hr.le, lt_iff_le_and_ne, and_iff_right hp.1,
    lt_iff_le_and_ne, and_iff_right hp.2, ne_comm, Ne, Ne,
    weak_lower_iff hk hr, weak_upper_iff hk hr, not_le, not_le]

end MidstreamGeopolitics
