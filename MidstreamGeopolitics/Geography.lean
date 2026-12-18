import MidstreamGeopolitics.Crisis

namespace MidstreamGeopolitics

variable {q m r x z f p : ℝ}

theorem quiet_iff (hr : 0 ≤ r) :
    pressure m r x = 0 ↔ x ≤ m-r ∨ m+r ≤ x := by
  unfold pressure gain
  rw [max_eq_left_iff]
  constructor
  · intro h
    by_contra! hc
    nlinarith [mul_pos (show 0 < x-(m-r) by linarith) (show 0 < m+r-x by linarith)]
  · rintro (h | h)
    · nlinarith [mul_nonneg (show 0 ≤ m-r-x by linarith) (show 0 ≤ m+r-x by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ x-(m-r) by linarith) (show 0 ≤ x-(m+r) by linarith)]

theorem active_iff (hr : 0 ≤ r) :
    0 < pressure m r x ↔ m-r < x ∧ x < m+r := by
  have h : 0 ≤ pressure m r x := le_max_left _ _
  rw [lt_iff_le_and_ne, and_iff_right h, ne_comm, Ne, quiet_iff hr, not_or, not_le, not_le]

theorem inside_formula (hx : Band (m-r) (m+r) x) :
    pressure m r x = (x-(m-r))*(m+r-x) := by
  obtain ⟨hl,hu⟩ := hx
  have h := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  unfold pressure gain
  rw [max_eq_right (by nlinarith : 0 ≤ r^2 - (x-m)^2)]
  ring

theorem peak_bound (m r x : ℝ) : pressure m r x ≤ r^2 := by
  exact max_le (sq_nonneg _) (sub_le_self _ (sq_nonneg _))

theorem unique_peak (hr : 0 < r) :
    pressure m r x = r^2 ↔ x = m := by
  constructor
  · intro h
    have ha := (active_iff hr.le).mp (h.symm ▸ sq_pos_of_pos hr : 0 < pressure m r x)
    rw [inside_formula ⟨ha.1.le,ha.2.le⟩] at h
    nlinarith
  · rintro rfl
    simp [pressure,gain, max_eq_right (sq_nonneg r)]

theorem rising (hx : m-r ≤ x) (hz : z ≤ m) (h : x < z) :
    pressure m r x < pressure m r z := by
  rw [inside_formula ⟨hx,by linarith⟩, inside_formula ⟨by linarith,by linarith⟩]
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 2*m-x-z by linarith)]

theorem falling (hx : m ≤ x) (hz : z ≤ m+r) (h : x < z) :
    pressure m r z < pressure m r x := by
  rw [inside_formula ⟨by linarith,hz⟩, inside_formula ⟨by linarith,by linarith⟩]
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < x+z-2*m by linarith)]

theorem mirror (m r x : ℝ) : pressure m r (2*m-x) = pressure m r x := by
  unfold pressure gain
  congr 1
  ring

theorem physical_quiet_iff (hr : 0 ≤ r) :
    pressure m r (pairs f p) = 0 ↔
      (f ≤ m-r ∨ p ≤ m-r) ∨ (m+r ≤ f ∧ m+r ≤ p) := by
  rw [quiet_iff hr, pairs, min_le_iff, le_min_iff]

theorem paired_reversal (h : Regular q m r) :
    pressure m r (pairs m (m-r)) = 0 ∧
    pressure m r (pairs (m-r) m) = 0 ∧
    pressure m r (pairs m m) = r^2 ∧
    pressure m r (pairs (m+r) (m+r)) = 0 := by
  have hr := h.1
  refine ⟨(physical_quiet_iff hr.le).mpr (.inl (.inr le_rfl)),
    (physical_quiet_iff hr.le).mpr (.inl (.inl le_rfl)), ?_,
    (physical_quiet_iff hr.le).mpr (.inr ⟨le_rfl,le_rfl⟩)⟩
  exact (unique_peak hr).mpr (min_self _)

end MidstreamGeopolitics
