import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MidstreamGeopolitics

/-- Qualified pairs of fab and packaging slots. -/
def pairs (f p : ℝ) := min f p

def cost (f p : ℝ) := f^2 + p^2

def Band (d b x : ℝ) := d ≤ x ∧ x ≤ b

variable {f p x y q d b : ℝ}

theorem matching_loss (f p : ℝ) :
    2 * pairs f p = f + p - |f - p| := by
  unfold pairs
  rcases le_total f p with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem fab_gain_iff (h : f < y) :
    pairs f p < pairs y p ↔ f < p := by
  unfold pairs
  rcases le_total p f with hp | hp
  · rw [min_eq_right hp, min_eq_right (hp.trans h.le)]
    simp [not_lt.mpr hp]
  · rw [min_eq_left hp, lt_min_iff]
    exact and_iff_right h

theorem complementary_jump (h : x < y) :
    pairs y x = pairs x x ∧ pairs x y = pairs x x ∧ pairs x x < pairs y y := by
  simp [pairs, min_eq_left h.le, min_eq_right h.le, h]

theorem cost_bound (hx : 0 ≤ x) (h : x ≤ pairs f p) :
    2 * x^2 ≤ cost f p := by
  obtain ⟨hf, hp⟩ := le_min_iff.mp h
  unfold cost
  nlinarith [mul_nonneg (sub_nonneg.mpr hf) hx, mul_nonneg (sub_nonneg.mpr hp) hx]

theorem efficient_pair_iff (hx : 0 ≤ x) (h : x ≤ pairs f p) :
    cost f p = 2 * x^2 ↔ f = x ∧ p = x := by
  obtain ⟨hf, hp⟩ := le_min_iff.mp h
  unfold cost
  constructor
  · intro he
    have hu : (f-x)^2 + (p-x)^2 ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hf) hx, mul_nonneg (sub_nonneg.mpr hp) hx]
    constructor <;> nlinarith [sq_nonneg (f-x), sq_nonneg (p-x)]
  · rintro ⟨rfl, rfl⟩
    ring

theorem procurement_iff (hx : 0 ≤ x) :
    (∃ f p, x ≤ pairs f p ∧ cost f p ≤ b) ↔ 2*x^2 ≤ b := by
  constructor
  · rintro ⟨f,p,h,hb⟩
    exact (cost_bound hx h).trans hb
  · intro hb
    exact ⟨x,x,by simp [pairs],by unfold cost; linarith⟩

theorem output_band (hf : Band d q f) (hp : Band d q p) :
    Band d q (pairs f p) :=
  ⟨le_min hf.1 hp.1, (min_le_left f p).trans hf.2⟩

theorem rebalance_saving (f p : ℝ) :
    cost f p - cost ((f+p)/2) ((f+p)/2) = (f-p)^2 / 2 := by
  unfold cost
  ring

end MidstreamGeopolitics
