import MidstreamGeopolitics.Transition

namespace MidstreamGeopolitics

def Valid (q d s u : ℝ) := 0 ≤ d ∧ d ≤ s ∧ d ≤ u ∧ min s u ≤ q

def Outcome (q m r d s u f p e y : ℝ) :=
  Nash d s u f p ∧ Crisis q (value q m r) (slope q m) (pairs f p) e y

def Guarantees (q m r t k d s u c : ℝ) := Valid q d s u ∧
  ∀ f p e y, Outcome q m r d s u f p e y → (pairs f p-t)^2 + k*y ≤ c

variable {q m r t k d s u x f p e y c : ℝ}

theorem outcome_iff (h : Valid q d s u) :
    Outcome q m r d s u f p e y ↔
      f = p ∧ Band d (min s u) f ∧ e = q-f ∧ y = pressure m r f := by
  obtain ⟨hd,hs,hu,hq⟩ := h
  rw [Outcome,nash_iff hd hs hu]
  constructor
  · rintro ⟨⟨rfl,hb⟩,hc⟩
    rw [pairs,min_self,continuation_iff (hb.2.trans hq)] at hc
    exact ⟨rfl,hb,hc⟩
  · rintro ⟨rfl,hb,hc⟩
    refine ⟨⟨rfl,hb⟩,?_⟩
    rw [pairs,min_self,continuation_iff (hb.2.trans hq)]
    exact hc

theorem guarantee_iff :
    Guarantees q m r t k d s u c ↔
      Valid q d s u ∧ ∀ z, Band d (min s u) z → loss m r t k z ≤ c := by
  constructor
  · rintro ⟨h,hall⟩
    refine ⟨h,fun z hz => ?_⟩
    have he := hall _ _ _ _ ((outcome_iff h).mpr ⟨rfl,hz,rfl,rfl⟩)
    rwa [pairs,min_self] at he
  · rintro ⟨h,hall⟩
    refine ⟨h,?_⟩
    intro f p e y ho
    obtain ⟨rfl,hb,rfl,rfl⟩ := (outcome_iff h).mp ho
    rw [pairs,min_self]
    exact hall _ hb

theorem implementable_iff :
    (∃ d s u, Guarantees q m r t k d s u c) ↔
      ∃ x, Band 0 q x ∧ loss m r t k x ≤ c := by
  constructor
  · rintro ⟨d,s,u,h⟩
    obtain ⟨⟨hd,hs,hu,hq⟩,hall⟩ := guarantee_iff.mp h
    exact ⟨d,⟨hd,(le_min hs hu).trans hq⟩,hall _ ⟨le_rfl,le_min hs hu⟩⟩
  · rintro ⟨z,⟨hl,hu⟩,hz⟩
    refine ⟨z,z,z,guarantee_iff.mpr ⟨⟨hl,le_rfl,le_rfl,by simpa⟩,?_⟩⟩
    rintro w ⟨h,h'⟩
    rwa [le_antisymm (h'.trans (min_le_left _ _)) h]

theorem physical_optimum (h : Regular q m r) (ht : Band 0 q t) (hk : 0 ≤ k)
    (hx : Optimal m r t k x) : Band 0 q x := by
  obtain ⟨hr,hm,hq⟩ := h
  rcases eq_or_lt_of_le (show 0 ≤ pressure m r t from le_max_left _ _) with he | he
  · rwa [(peaceful_target hk he.symm).mp hx]
  · obtain ⟨hl,hu⟩ := (active_iff hr.le).mp he
    obtain ⟨ha,hb⟩ := ((restrict_optimum ⟨hl.le,hu.le⟩).mp hx).1
    exact ⟨by linarith,by linarith⟩

theorem minimax_value (h : Regular q m r) (ht : Band 0 q t) (hk : 0 ≤ k)
    (hx : Optimal m r t k x) :
    (∃ d s u, Guarantees q m r t k d s u c) ↔ loss m r t k x ≤ c := by
  rw [implementable_iff]
  constructor
  · rintro ⟨z,_,hz⟩
    exact (hx z).trans hz
  · exact fun he => ⟨x,physical_optimum h ht hk hx,he⟩

theorem optimal_contract_iff (hx : Optimal m r t k x) :
    Guarantees q m r t k d s u (loss m r t k x) ↔
      Valid q d s u ∧ ∀ z, Band d (min s u) z → Optimal m r t k z := by
  rw [guarantee_iff]
  exact ⟨fun ⟨h,ha⟩ => ⟨h,fun z hz w => (ha z hz).trans (hx w)⟩,
    fun ⟨h,ha⟩ => ⟨h,fun z hz => ha z hz x⟩⟩

theorem latitude_iff (ht : Band (m-r) (m+r) t) (hx : Optimal m r t k x)
    (hs : d < min s u) :
    Guarantees q m r t k d s u (loss m r t k x) ↔
      Valid q d s u ∧ k = 1 ∧ t = m ∧ m-r ≤ d ∧ min s u ≤ m+r := by
  rw [optimal_contract_iff hx]
  constructor
  · rintro ⟨h,hall⟩
    let b := min s u
    let w := (d+b)/2
    have hd : Optimal m r t k d := hall d ⟨le_rfl,hs.le⟩
    have hb : Optimal m r t k b := hall b ⟨hs.le,le_rfl⟩
    have dw : d < w := by unfold w b; linarith
    have wb : w < b := by unfold w b; linarith
    have hw := hall w ⟨dw.le,wb.le⟩
    have ld := ((restrict_optimum ht).mp hd).1
    have ub := ((restrict_optimum ht).mp hb).1
    have hw' := ((restrict_optimum ht).mp hw).1
    have hz : (w-d)*((1-k)*(w+d)-2*(t-k*m)) = 0 := by
      rw [← loss_difference hw' ld]
      exact sub_eq_zero.mpr (le_antisymm (hw d) (hd w))
    have hy : (b-d)*((1-k)*(b+d)-2*(t-k*m)) = 0 := by
      rw [← loss_difference ub ld]
      exact sub_eq_zero.mpr (le_antisymm (hb d) (hd b))
    have h1 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr dw.ne')
    have h2 := (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr hs.ne')
    have hk : (1-k)*(b-w) = 0 := by linarith only [h1,h2]
    have he := (mul_eq_zero.mp hk).resolve_right (sub_ne_zero.mpr wb.ne')
    have ke : k = 1 := by linarith
    rw [ke] at h1
    exact ⟨h,ke,by linarith,ld.1,ub.2⟩
  · rintro ⟨h,rfl,rfl,hl,hu⟩
    have hr : 0 ≤ r := by linarith [ht.1]
    exact ⟨h,fun _ hz => (critical_plateau hr).mpr ⟨hl.trans hz.1,hz.2.trans hu⟩⟩

end MidstreamGeopolitics
