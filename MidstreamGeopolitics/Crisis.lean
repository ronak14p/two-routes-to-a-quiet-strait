import MidstreamGeopolitics.Matching

namespace MidstreamGeopolitics

def reward (v z : ℝ) := 2*v*z - z^2

def Responds (v z : ℝ) := 0 ≤ z ∧ ∀ w : ℝ, 0 ≤ w → reward v w ≤ reward v z

def incentive (v a x e : ℝ) := v - a*x - e^2

def Crisis (q v a x e y : ℝ) :=
  Responds (q-x) e ∧ Responds (incentive v a x e) y

def value (q m r : ℝ) := q^2 - m^2 + r^2

def slope (q m : ℝ) := 2*(q-m)

def gain (m r x : ℝ) := r^2 - (x-m)^2

def pressure (m r x : ℝ) := max 0 (gain m r x)

def Regular (q m r : ℝ) := 0 < r ∧ r < m ∧ m+r < q

variable {q v a x e y z m r : ℝ}

theorem deviation_bound (hz : 0 ≤ z) :
    (z - max 0 v)^2 ≤ reward v (max 0 v) - reward v z := by
  unfold reward
  rcases le_total 0 v with h | h
  · rw [max_eq_right h]
    exact le_of_eq (by ring)
  · rw [max_eq_left h]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hz]

theorem response_iff : Responds v z ↔ z = max 0 v := by
  constructor
  · rintro ⟨hz,h⟩
    nlinarith [deviation_bound (v := v) hz, h _ (le_max_left 0 v)]
  · rintro rfl
    refine ⟨le_max_left _ _,fun w hw => ?_⟩
    nlinarith [deviation_bound (v := v) hw, sq_nonneg (w - max 0 v)]

theorem crisis_iff (hx : x ≤ q) :
    Crisis q v a x e y ↔ e = q-x ∧ y = max 0 (v - a*x - (q-x)^2) := by
  unfold Crisis incentive
  rw [response_iff, response_iff, max_eq_right (sub_nonneg.mpr hx)]
  constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩

theorem primitive_center (q v a x : ℝ) :
    incentive v a x (q-x) =
      (v - q^2 + (q-a/2)^2) - (x-(q-a/2))^2 := by
  unfold incentive
  ring

theorem positive_primitives (h : Regular q m r) :
    0 < slope q m ∧ 0 < value q m r ∧ value q m r < q^2 := by
  obtain ⟨hr,hm,hq⟩ := h
  unfold slope value
  have hqm : m < q := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith [mul_pos (sub_pos.mpr hqm) (show 0 < q+m by linarith)]
  · nlinarith [mul_pos (sub_pos.mpr hm) (show 0 < m+r by linarith)]

theorem reduced_gain (q m r x : ℝ) :
    incentive (value q m r) (slope q m) x (q-x) = gain m r x := by
  unfold incentive value slope gain
  ring

theorem continuation_iff (hx : x ≤ q) :
    Crisis q (value q m r) (slope q m) x e y ↔ e = q-x ∧ y = pressure m r x := by
  rw [crisis_iff hx]
  unfold pressure
  rw [← reduced_gain q m r x]
  rfl

theorem fixed_effort_decline (ha : 0 < a) (h : x < z) :
    incentive v a z e < incentive v a x e := by
  unfold incentive
  linarith [mul_lt_mul_of_pos_left h ha]

theorem feedback_increment (q v a x z : ℝ) :
    incentive v a z (q-z) - incentive v a x (q-x) =
      (z-x)*(2*q-a-x-z) := by
  unfold incentive
  ring

theorem global_peace_iff (hm : q-a/2 ≤ q) :
    (∀ x : ℝ, x ≤ q → incentive v a x (q-x) ≤ 0) ↔
      v - q^2 + (q-a/2)^2 ≤ 0 := by
  constructor
  · intro h
    have hc := h _ hm
    rw [primitive_center] at hc
    simpa using hc
  · intro h x _
    rw [primitive_center]
    linarith [sq_nonneg (x-(q-a/2))]

end MidstreamGeopolitics
