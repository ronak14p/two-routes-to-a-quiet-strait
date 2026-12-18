import MidstreamGeopolitics.Design

namespace MidstreamGeopolitics

/-- Parameters shared by all experiments. The contracts and policy targets vary. -/
def Scenario : Prop :=
  Regular 10 5 3 ∧ value 10 5 3 = 84 ∧ slope 10 5 = 10 ∧
  pairs 2 8 = 2 ∧ cost 2 8 = 68 ∧ pairs 5 5 = 5 ∧ cost 5 5 = 50 ∧
  incentive 84 10 2 8 = 0 ∧ incentive 84 10 5 8 = -30 ∧
  gain 5 3 2 = 0 ∧ gain 5 3 5 = 9 ∧ gain 5 3 8 = 0 ∧
  Band 2 8 4 ∧ Band 2 8 5 ∧ Band 2 8 6 ∧ Valid 10 2 8 9 ∧ Valid 10 8 8 9 ∧
  (0 : ℝ) < 1/2 ∧ (1 : ℝ)/2 < 1 ∧ (1 : ℝ) < 2

def SelectionCase : Prop :=
  Outcome 10 5 3 2 8 9 2 2 8 0 ∧ Outcome 10 5 3 2 8 9 5 5 5 9 ∧
  Outcome 10 5 3 2 8 9 8 8 2 0 ∧ ¬ Robust 2 8 9 5 3 ∧ Robust 8 8 9 5 3 ∧
  profit 2 8 2 2 = 28 ∧ profit 2 9 2 2 = 32 ∧ bill 8 9 2 = 68 ∧
  profit 2 8 5 5 = 55 ∧ profit 2 9 5 5 = 65 ∧ bill 8 9 5 = 170 ∧
  profit 2 8 8 8 = 64 ∧ profit 8 8 8 8 = 64 ∧ profit 2 9 8 8 = 80 ∧
  profit 8 9 8 8 = 80 ∧ bill 8 9 8 = 272

def BudgetCase : Prop :=
  ∀ b : ℝ, (∃ d s u, 0 ≤ d ∧ d ≤ s ∧ d ≤ u ∧ Robust d s u 5 3 ∧
    ∀ f p, Nash d s u f p → 4 ≤ pairs f p ∧ bill s u (pairs f p) ≤ b) ↔ 256 ≤ b

def PolicyCase : Prop :=
  (∀ x, Optimal 5 3 4 (1/2) x ↔ x = 3) ∧ (∀ x, Optimal 5 3 6 (1/2) x ↔ x = 7) ∧
  (∀ x, Optimal 5 3 4 2 x ↔ x = 2) ∧ (∀ x, Optimal 5 3 6 2 x ↔ x = 8) ∧
  (∀ x, Optimal 5 3 5 1 x ↔ Band 2 8 x) ∧ (∀ x, Optimal 5 3 5 2 x ↔ x = 2 ∨ x = 8) ∧
  (∀ x, Optimal 5 3 2 2 x ↔ x = 2) ∧
  pressure 5 3 3 = 5 ∧ pressure 5 3 7 = 5 ∧ pressure 5 3 2 = 0 ∧
  pressure 5 3 5 = 9 ∧ pressure 5 3 8 = 0 ∧ loss 5 3 5 1 5 = 9 ∧
  loss 5 3 5 2 2 = 9 ∧ loss 5 3 2 2 2 = 0 ∧
  loss 5 3 4 (1/2) 3 = 7/2 ∧ loss 5 3 6 (1/2) 7 = 7/2 ∧
  loss 5 3 4 2 2 = 4 ∧ loss 5 3 6 2 8 = 4 ∧ loss 5 3 5 2 8 = 9

def DesignCase : Prop :=
  Guarantees 10 5 3 5 1 2 8 9 9 ∧ ¬ Guarantees 10 5 3 5 2 2 8 9 9 ∧
  Guarantees 10 5 3 5 2 8 8 9 9 ∧
  ∀ c, (∃ d s u, Guarantees 10 5 3 4 (1/2) d s u c) ↔ 7/2 ≤ c

theorem scenario_witness : Scenario := by
  norm_num [Scenario,Regular,value,slope,pairs,cost,incentive,gain,Band,Valid,min_def]

theorem selection_witness : SelectionCase := by
  have h : Valid 10 2 8 9 := by norm_num [Valid,min_def]
  unfold SelectionCase
  rw [outcome_iff h,outcome_iff h,outcome_iff h,
    robust_iff (by norm_num : (0:ℝ) ≤ 2) (by norm_num) (by norm_num) (by norm_num),
    robust_iff (by norm_num : (0:ℝ) ≤ 8) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Band,pressure,gain,profit,pairs,bill,min_def,max_def]

theorem budget_witness : BudgetCase := by
  intro b
  rw [robust_budget_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num [max_def]

theorem policy_witness : PolicyCase := by
  have ht : Band (5-3) (5+3) 4 := by norm_num [Band]
  have hu : Band (5-3) (5+3) 6 := by norm_num [Band]
  have hr : (0 : ℝ) ≤ 3 := by norm_num
  have hk : (1:ℝ)/2 < 1 := by norm_num
  have hs : (1:ℝ) < 2 := by norm_num
  have hp : pressure 5 3 2 = 0 := by norm_num [pressure,gain,max_def]
  unfold PolicyCase
  simp only [weak_optimum hk ht,weak_optimum hk hu,strong_lower ht (by norm_num) hs.le,
    strong_upper hu (by norm_num) hs.le,critical_plateau hr,strong_split hr hs,
    peaceful_target (by norm_num : (0:ℝ) ≤ 2) hp]
  norm_num [loss,pressure,gain,policy,reply,vertex,min_def,max_def]

theorem design_witness : DesignCase := by
  have hr : Regular 10 5 3 := by norm_num [Regular]
  have hp : Optimal 5 3 5 1 5 := (critical_plateau hr.1.le).mpr (by norm_num [Band])
  have hs : Optimal 5 3 5 2 8 :=
    (strong_split hr.1.le (by norm_num)).mpr (.inr (by norm_num))
  have hw : Optimal 5 3 4 (1/2) 3 := (policy_witness.1 3).mpr rfl
  have he : loss 5 3 5 1 5 = 9 := by norm_num [loss,pressure,gain,max_def]
  have hf : loss 5 3 5 2 8 = 9 := by norm_num [loss,pressure,gain,max_def]
  have hm : loss 5 3 4 (1/2) 3 = 7/2 := by norm_num [loss,pressure,gain,max_def]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← he,latitude_iff (by norm_num [Band]) hp (by norm_num [he,hf,min_def])]
    norm_num [he,hf,Valid,min_def]
  · rw [← hf,latitude_iff (by norm_num [Band]) hs (by norm_num [he,hf,min_def])]
    norm_num
  · rw [← hf,optimal_contract_iff hs]
    refine ⟨by norm_num [he,hf,Valid,min_def],fun z hz => ?_⟩
    norm_num [he,hf,Band,min_def] at hz
    rwa [le_antisymm hz.2 hz.1]
  · intro c
    rw [minimax_value hr (by norm_num [Band]) (by norm_num) hw,hm]

theorem master_feasibility : Scenario ∧ SelectionCase ∧ BudgetCase ∧ PolicyCase ∧ DesignCase :=
  ⟨scenario_witness,selection_witness,budget_witness,policy_witness,design_witness⟩

end MidstreamGeopolitics
