import GrahamR.PhysicalSlotCover
import GrahamR.EventRowsData
import GrahamR.Budget7997
import GrahamR.Tower

namespace GrahamR.Refined7997
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem rows_length : rows.length = budgetRows.length := by native_decide

def slotIndex : SlotEvent → ℕ
  | .inl (.inl (_,a),_) => singleBudgetIndex a.val
  | .inl (.inr (_,ab),_) => jointBudgetIndex ab.val.1 ab.val.2
  | .inr m => singleBudgetIndex m.2.val

theorem slotIndex_lt (g : SlotEvent) : slotIndex g < budgetRows.length := by
  rcases g with ⟨e,k⟩|m
  · rcases e with ⟨s,a⟩|⟨s,ab⟩
    · exact singleBudgetIndex_lt a.val
    · exact jointBudgetIndex_lt ab.val.1 ab.val.2
  · exact singleBudgetIndex_lt m.2.val

theorem slotRow_eq (g : SlotEvent) :
    slotBudgetRow g = budgetRows.get ⟨slotIndex g, slotIndex_lt g⟩ := by
  rcases g with ⟨e,k⟩|m
  · rcases e with ⟨s,a⟩|⟨s,ab⟩ <;> rfl
  · rfl

def row (g : SlotEvent) : BudgetRow :=
  rows.get ⟨slotIndex g, by rw [rows_length]; exact slotIndex_lt g⟩

theorem row_ok (g : SlotEvent) : RowOK p (row g) :=
  rows_ok _ (List.get_mem _ _)

private theorem keys_checked : ∀ i : Fin budgetRows.length,
    let a := budgetRows.get i
    let b := rows.get ⟨i.val, by rw [rows_length]; exact i.isLt⟩
    (a.t,a.d,a.m) = (b.t,b.d,b.m) := by native_decide

theorem row_keys (g : SlotEvent) :
    ((slotBudgetRow g).t,(slotBudgetRow g).d,(slotBudgetRow g).m) =
      ((row g).t,(row g).d,(row g).m) := by
  rw [slotRow_eq]
  exact keys_checked ⟨slotIndex g, slotIndex_lt g⟩

end GrahamR.Refined7997

namespace GrahamR

theorem bound7997_of_forces (h : Forces (dimension 7997)) : Nstar < tower 3 16003 := by
  have hh : Nstar ≤ dimension 7997 := Nat.sInf_le h
  exact lt_of_le_of_lt hh (dimension_lt_tower 7997 (by decide))

end GrahamR
