import MidstreamGeopolitics.Policy

namespace MidstreamGeopolitics

variable {m r t k x : ℝ}

theorem lower_gap (hx : Band (m-r) (m+r) x) (t k : ℝ) :
    loss m r t k x - loss m r t k (m-r) =
      (x-(m-r))*(2*(m-t)+(k-1)*(m+r-x)) := by
  rw [loss_difference hx ⟨le_rfl,hx.1.trans hx.2⟩]
  ring

theorem upper_gap (hx : Band (m-r) (m+r) x) (t k : ℝ) :
    loss m r t k x - loss m r t k (m+r) =
      (m+r-x)*(2*(t-m)+(k-1)*(x-(m-r))) := by
  rw [loss_difference hx ⟨hx.1.trans hx.2,le_rfl⟩]
  ring

theorem strong_lower (ht : Band (m-r) (m+r) t) (hl : t < m) (hk : 1 ≤ k) :
    Optimal m r t k x ↔ x = m-r := by
  have hb : Band (m-r) (m+r) (m-r) := ⟨le_rfl,ht.1.trans ht.2⟩
  rw [restrict_optimum ht]
  constructor
  · rintro ⟨hx,h⟩
    by_contra he
    have hpos := mul_pos (sub_pos.mpr (lt_of_le_of_ne hx.1 (Ne.symm he)))
      (add_pos_of_pos_of_nonneg (show 0 < 2*(m-t) by linarith)
        (mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hx.2)))
    linarith [lower_gap hx t k,h _ hb]
  · intro he
    rw [he]
    refine ⟨hb,fun z hz => ?_⟩
    rw [← sub_nonneg, lower_gap hz]
    exact mul_nonneg (sub_nonneg.mpr hz.1) (add_nonneg (by linarith)
      (mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hz.2)))

theorem strong_upper (ht : Band (m-r) (m+r) t) (hu : m < t) (hk : 1 ≤ k) :
    Optimal m r t k x ↔ x = m+r := by
  have hb : Band (m-r) (m+r) (m+r) := ⟨ht.1.trans ht.2,le_rfl⟩
  rw [restrict_optimum ht]
  constructor
  · rintro ⟨hx,h⟩
    by_contra he
    have hpos := mul_pos (sub_pos.mpr (lt_of_le_of_ne hx.2 he))
      (add_pos_of_pos_of_nonneg (show 0 < 2*(t-m) by linarith)
        (mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hx.1)))
    linarith [upper_gap hx t k,h _ hb]
  · intro he
    rw [he]
    refine ⟨hb,fun z hz => ?_⟩
    rw [← sub_nonneg, upper_gap hz]
    exact mul_nonneg (sub_nonneg.mpr hz.2) (add_nonneg (by linarith)
      (mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hz.1)))

theorem critical_plateau (hr : 0 ≤ r) :
    Optimal m r m 1 x ↔ Band (m-r) (m+r) x := by
  have ht : Band (m-r) (m+r) m := ⟨by linarith,by linarith⟩
  rw [restrict_optimum ht]
  refine ⟨And.left,fun hx => ⟨hx,fun z hz => ?_⟩⟩
  rw [← sub_nonneg,loss_difference hz hx]
  simp

theorem strong_split (hr : 0 ≤ r) (hk : 1 < k) :
    Optimal m r m k x ↔ x = m-r ∨ x = m+r := by
  have ht : Band (m-r) (m+r) m := ⟨by linarith,by linarith⟩
  have lo : Band (m-r) (m+r) (m-r) := ⟨le_rfl,by linarith⟩
  have hi : Band (m-r) (m+r) (m+r) := ⟨by linarith,le_rfl⟩
  rw [restrict_optimum ht]
  constructor
  · rintro ⟨hx,h⟩
    by_contra! he
    have hpos := mul_pos (sub_pos.mpr (lt_of_le_of_ne hx.1 (Ne.symm he.1)))
      (mul_pos (sub_pos.mpr hk) (sub_pos.mpr (lt_of_le_of_ne hx.2 he.2)))
    linarith [lower_gap hx m k,h _ lo]
  · rintro (he | he) <;> rw [he]
    · refine ⟨lo,fun z hz => ?_⟩
      rw [← sub_nonneg,lower_gap hz]
      exact mul_nonneg (sub_nonneg.mpr hz.1) (add_nonneg (by linarith)
        (mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hz.2)))
    · refine ⟨hi,fun z hz => ?_⟩
      rw [← sub_nonneg,upper_gap hz]
      exact mul_nonneg (sub_nonneg.mpr hz.2) (add_nonneg (by linarith)
        (mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hz.1)))

theorem optimal_exists (hr : 0 < r) (hk : 0 ≤ k) (m t : ℝ) :
    ∃ x, Optimal m r t k x := by
  by_cases ht : Band (m-r) (m+r) t
  · rcases lt_or_ge k 1 with hw | hw
    · exact ⟨_,(weak_optimum hw ht).mpr rfl⟩
    rcases lt_trichotomy t m with h | h | h
    · exact ⟨_,(strong_lower ht h hw).mpr rfl⟩
    · subst t
      rcases hw.eq_or_lt with he | he
      · subst k
        exact ⟨_,(critical_plateau hr.le).mpr ht⟩
      exact ⟨_,(strong_split hr.le he).mpr (.inl rfl)⟩
    exact ⟨_,(strong_upper ht h hw).mpr rfl⟩
  · have hq : pressure m r t = 0 := by
      rw [quiet_iff hr.le]
      by_contra! hc
      exact ht ⟨hc.1.le,hc.2.le⟩
    exact ⟨_,(peaceful_target hk hq).mpr rfl⟩

end MidstreamGeopolitics
