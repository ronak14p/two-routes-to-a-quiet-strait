import MidstreamGeopolitics.Geography

namespace MidstreamGeopolitics

/-- A base credit for qualified slots and a supplement for matched slots. -/
def profit (d s f p : ℝ) := 2*d*f + 2*(s-d)*pairs f p - f^2

def reply (d s p : ℝ) := max d (min s p)

def Best (d s f p : ℝ) :=
  0 ≤ f ∧ ∀ w : ℝ, 0 ≤ w → profit d s w p ≤ profit d s f p

def Nash (d s t f p : ℝ) := Best d s f p ∧ Best d t p f

variable {d s t f p w x : ℝ}

theorem contract_regret (hs : d ≤ s) (p w : ℝ) :
    (w-reply d s p)^2 ≤ profit d s (reply d s p) p - profit d s w p := by
  unfold reply profit pairs
  rcases le_total p d with h | h
  · rw [max_eq_left ((min_le_right s p).trans h), min_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (min_le_right w p))]
  rw [max_eq_right (le_min hs h)]
  rcases le_total s p with k | k
  · rw [min_eq_left k, min_eq_left k]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (min_le_left w p))]
  rw [min_eq_right k, min_self]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (min_le_left w p)),
    mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr (min_le_right w p))]

theorem best_iff (hd : 0 ≤ d) (hs : d ≤ s) :
    Best d s f p ↔ f = reply d s p := by
  have hn : 0 ≤ reply d s p := hd.trans (le_max_left _ _)
  constructor
  · rintro ⟨_,h⟩
    nlinarith [h _ hn, contract_regret hs p f]
  · rintro rfl
    refine ⟨hn, fun w _ => ?_⟩
    nlinarith [contract_regret hs p w, sq_nonneg (w-reply d s p)]

theorem nash_iff (hd : 0 ≤ d) (hs : d ≤ s) (ht : d ≤ t) :
    Nash d s t f p ↔ f = p ∧ Band d (min s t) f := by
  rw [Nash,best_iff hd hs,best_iff hd ht]
  unfold reply
  constructor
  · rintro ⟨hf,hp⟩
    have df : d ≤ f := hf.symm ▸ le_max_left _ _
    have dp : d ≤ p := hp.symm ▸ le_max_left _ _
    rw [max_eq_right (le_min hs dp)] at hf
    rw [max_eq_right (le_min ht df)] at hp
    have eq := le_antisymm (hf.le.trans (min_le_right _ _)) (hp.le.trans (min_le_right _ _))
    exact ⟨eq,df,le_min (hf.le.trans (min_le_left _ _)) (eq.le.trans (hp.le.trans (min_le_left _ _)))⟩
  · rintro ⟨rfl,hl,hu⟩
    obtain ⟨h,k⟩ := le_min_iff.mp hu
    simp [min_eq_right h,min_eq_right k,max_eq_right hl]

theorem attainable_iff (hd : 0 ≤ d) (hs : d ≤ s) (ht : d ≤ t) :
    (∃ f p, Nash d s t f p ∧ pairs f p = x) ↔ Band d (min s t) x := by
  constructor
  · rintro ⟨f,p,hn,rfl⟩
    obtain ⟨rfl,h⟩ := (nash_iff hd hs ht).mp hn
    simpa [pairs] using h
  · intro h
    exact ⟨x,x,(nash_iff hd hs ht).mpr ⟨rfl,h⟩,min_self _⟩

theorem unique_contract_iff (hd : 0 ≤ d) (hs : d ≤ s) (ht : d ≤ t) :
    (∀ f p, Nash d s t f p → f = x ∧ p = x) ↔ d = x ∧ min s t = x := by
  have h := nash_iff (f := d) (p := d) hd hs ht
  have k := nash_iff (f := min s t) (p := min s t) hd hs ht
  constructor
  · intro hall
    exact ⟨(hall _ _ (h.mpr ⟨rfl,le_rfl,le_min hs ht⟩)).1,
      (hall _ _ (k.mpr ⟨rfl,le_min hs ht,le_rfl⟩)).1⟩
  · rintro ⟨rfl,he⟩ f p hn
    obtain ⟨rfl,hl,hu⟩ := (nash_iff hd hs ht).mp hn
    have eq := le_antisymm (hu.trans he.le) hl
    exact ⟨eq,eq⟩

theorem matched_surplus (s d x z : ℝ) :
    profit d s z z - profit d s x x = (z-x)*(2*s-x-z) := by
  simp only [profit,pairs,min_self]
  ring

theorem common_improvement (h : x < w) (hw : w ≤ min s t) (d : ℝ) :
    profit d s x x < profit d s w w ∧ profit d t x x < profit d t w w := by
  obtain ⟨hs,ht⟩ := le_min_iff.mp hw
  constructor <;> rw [← sub_pos, matched_surplus] <;>
    exact mul_pos (sub_pos.mpr h) (by linarith)

theorem top_dominates (hd : 0 ≤ d) (hs : d ≤ s) (ht : d ≤ t)
    (hn : Nash d s t f p) (hne : f ≠ min s t) :
    profit d s f p < profit d s (min s t) (min s t) ∧
    profit d t p f < profit d t (min s t) (min s t) := by
  obtain ⟨rfl,_,hu⟩ := (nash_iff hd hs ht).mp hn
  exact common_improvement (lt_of_le_of_ne hu hne) le_rfl d

theorem split_invariance (a d s x : ℝ) : profit a s x x = profit d s x x := by
  simp only [profit,pairs,min_self]
  ring

end MidstreamGeopolitics
