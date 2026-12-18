import MidstreamGeopolitics.Contracts

namespace MidstreamGeopolitics

def Robust (d s t m r : ℝ) :=
  ∀ f p, Nash d s t f p → pressure m r (pairs f p) = 0

def bill (s t x : ℝ) := 2*(s+t)*x

variable {d s t b m r x q : ℝ}

theorem closest_feasible (h : d ≤ b) (m : ℝ) : Band d b (reply d b m) :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem distance_regret (hx : Band d b x) (m : ℝ) :
    (x-reply d b m)^2 ≤ (x-m)^2 - (reply d b m-m)^2 := by
  obtain ⟨hl,hu⟩ := hx
  unfold reply
  rcases le_total m d with h | h
  · rw [max_eq_left ((min_le_right b m).trans h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)]
  rw [max_eq_right (le_min (hl.trans hu) h)]
  rcases le_total b m with k | k
  · rw [min_eq_left k]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr k)]
  rw [min_eq_right k]
  simp

theorem worst_pressure (hx : Band d b x) (m r : ℝ) :
    pressure m r x ≤ pressure m r (reply d b m) := by
  apply max_le_max le_rfl
  unfold gain
  nlinarith [distance_regret hx m,sq_nonneg (x-reply d b m)]

theorem worst_equilibrium (hd : 0 ≤ d) (hs : d ≤ s) (ht : d ≤ t) (m r : ℝ) :
    let z := reply d (min s t) m
    Nash d s t z z ∧ ∀ f p, Nash d s t f p → pressure m r (pairs f p) ≤ pressure m r z := by
  refine ⟨(nash_iff hd hs ht).mpr ⟨rfl,closest_feasible (le_min hs ht) m⟩, ?_⟩
  intro f p hn
  exact worst_pressure ((attainable_iff hd hs ht).mp ⟨f,p,hn,rfl⟩) m r

theorem robust_iff (hd : 0 ≤ d) (hs : d ≤ s) (ht : d ≤ t) (hr : 0 < r) :
    Robust d s t m r ↔ min s t ≤ m-r ∨ m+r ≤ d := by
  constructor
  · intro h
    have hn := (worst_equilibrium hd hs ht m r).1
    have he := h _ _ hn
    rw [pairs,min_self,quiet_iff hr.le] at he
    unfold reply at he
    rw [max_le_iff,min_le_iff,le_max_iff,le_min_iff] at he
    rcases he with ⟨_,h | h⟩ | h | ⟨_,h⟩
    · exact .inl h
    · linarith
    · exact .inr h
    · linarith
  · intro h f p hn
    obtain ⟨hl,hu⟩ := (attainable_iff hd hs ht).mp ⟨f,p,hn,rfl⟩
    exact (quiet_iff hr.le).mpr (h.imp (hu.trans ·) (·.trans hl))

theorem full_risk_iff (hd : 0 ≤ d) (hs : d ≤ s) (ht : d ≤ t) (hr : 0 < r) :
    (∃ f p, Nash d s t f p ∧ pressure m r (pairs f p) = r^2) ↔ Band d (min s t) m := by
  simp only [unique_peak hr]
  exact attainable_iff hd hs ht

theorem robust_target_iff (hd : 0 ≤ d) (hs : d ≤ s) (ht : d ≤ t)
    (hr : 0 < r) (hx : m-r < x) :
    (Robust d s t m r ∧ ∀ f p, Nash d s t f p → x ≤ pairs f p) ↔
      max x (m+r) ≤ d := by
  rw [robust_iff hd hs ht hr, max_le_iff]
  constructor
  · rintro ⟨h,hall⟩
    have hn := (nash_iff hd hs ht).mpr (show d = d ∧ Band d (min s t) d from
      ⟨rfl,le_rfl,le_min hs ht⟩)
    have k := hall _ _ hn
    rw [pairs,min_self] at k
    exact ⟨k,h.resolve_left (not_le.mpr (hx.trans_le (k.trans (le_min hs ht))))⟩
  · rintro ⟨k,h⟩
    exact ⟨.inr h,fun f p hn => k.trans ((attainable_iff hd hs ht).mp ⟨f,p,hn,rfl⟩).1⟩

theorem fiscal_bound (hd : 0 ≤ d) (hx : Band d (min s t) x) :
    4*x^2 ≤ bill s t x := by
  have hn := hd.trans hx.1
  obtain ⟨hs,ht⟩ := le_min_iff.mp hx.2
  unfold bill
  nlinarith [mul_le_mul_of_nonneg_right hs hn,mul_le_mul_of_nonneg_right ht hn]

theorem robust_budget_iff (hr : 0 < r) (hx : m-r < x) (hm : r < m) :
    (∃ d s t, 0 ≤ d ∧ d ≤ s ∧ d ≤ t ∧ Robust d s t m r ∧
      ∀ f p, Nash d s t f p → x ≤ pairs f p ∧ bill s t (pairs f p) ≤ b) ↔
      4*(max x (m+r))^2 ≤ b := by
  let z := max x (m+r)
  have hz : 0 ≤ z := le_trans (by linarith : 0 ≤ x) (le_max_left _ _)
  constructor
  · rintro ⟨d,s,t,hd,hs,ht,h,hall⟩
    have k := (robust_target_iff hd hs ht hr hx).mp ⟨h,fun f p hn => (hall f p hn).1⟩
    have hn : Nash d s t d d := (nash_iff hd hs ht).mpr ⟨rfl,le_rfl,le_min hs ht⟩
    have hb := (hall _ _ hn).2
    rw [pairs,min_self] at hb
    have hl := fiscal_bound hd (show Band d (min s t) d from ⟨le_rfl,le_min hs ht⟩)
    change z ≤ d at k
    change 4*z^2 ≤ b
    nlinarith [mul_nonneg (sub_nonneg.mpr k) (add_nonneg hd hz)]
  · intro h
    refine ⟨z,z,z,hz,le_rfl,le_rfl,(robust_iff hz le_rfl le_rfl hr).mpr
      (.inr (le_max_right _ _)), ?_⟩
    intro f p hn
    obtain ⟨hf,hp⟩ := (unique_contract_iff hz le_rfl le_rfl).mpr ⟨rfl,min_self _⟩ f p hn
    rw [hf,hp,pairs,min_self]
    refine ⟨le_max_left _ _,?_⟩
    unfold bill
    change 4*z^2 ≤ b at h
    linarith

end MidstreamGeopolitics
