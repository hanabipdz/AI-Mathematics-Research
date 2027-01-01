import GrahamR.RefinedSlots
import GrahamR.SlotSumsGeneric

namespace GrahamR.Refined7997
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 0

def singleCost (a : CycleNode) : ℕ :=
  (rows.get ⟨singleBudgetIndex a, by rw [rows_length]; exact singleBudgetIndex_lt a⟩).c

def jointCost (a b : CycleNode) : ℕ :=
  (rows.get ⟨jointBudgetIndex a b, by rw [rows_length]; exact jointBudgetIndex_lt a b⟩).c

theorem cost_check :
    15 * (2592 * (∑ a : {a : CycleNode // cycleBlockedSingle a = true}, singleCost a.val) +
      6480 * (∑ a : {ab : CycleNode × CycleNode // cycleBlockedPair ab.1 ab.2 = true},
        jointCost a.val.1 a.val.2)) +
      1296 * (∑ a : {a : CycleNode // cycleMark a = true}, singleCost a.val) = cost := by
  native_decide

theorem row_sum : (∑ g : SlotEvent, (row g).c) = cost := by
  calc
    _ = ∑ g : SlotEvent, slotFn singleCost jointCost g := by
      apply Finset.sum_congr rfl
      intro g hg
      rcases g with ⟨e,k⟩|m
      · rcases e with ⟨s,a⟩|⟨s,ab⟩ <;> rfl
      · rfl
    _ = _ := (slotFn_sum singleCost jointCost).trans cost_check

end
end GrahamR.Refined7997
