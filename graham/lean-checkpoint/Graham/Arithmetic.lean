import Graham.BudgetTypes
import Graham.Data.Weights

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Graham

theorem weights_arithmetic : ∀ r ∈ weights, rowArithmetic r := by
  native_decide

theorem weighted_cost : (weights.map fun r => r.multiplicity * r.cost).sum = budgetW := by
  native_decide

theorem final_numeric_gaps :
    exceptional * budgetScale < 2^budgetP ∧ budgetW + 1 < budgetScale ∧
    budgetScale - budgetW - 1 = 4987853714486511 ∧ 2*budgetP+8 = 34952 := by
  native_decide

end Graham
