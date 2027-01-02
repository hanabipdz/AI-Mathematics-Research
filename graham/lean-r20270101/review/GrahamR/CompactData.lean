import GrahamR.PhysicalSlotCover
import GrahamR.CompactBudget
import GrahamR.Tower
import GrahamR.PlanStrength
import GrahamR.CompactSlotCard

namespace GrahamR.CompactData
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def p : ℕ := 18120
theorem p_eq : p = 18120 := rfl
attribute [irreducible] p
def row : SlotEvent → BudgetRow
  | .inl (.inr (_,ab),_) =>
      if 40 < strongMT ab.val.1 + strongMT ab.val.2 then ⟨43, 419368, 35, 1023, 1, 0⟩
      else ⟨41, 2^20, 35, 1023, 1, 0⟩
  | _ => ⟨53, 4536, 35, 1023, 1, 0⟩

private theorem joint_high_check : Compact.RowOK 18120 ⟨43, 419368, 35, 1023, 1, 0⟩ := by native_decide
private theorem joint_low_check : Compact.RowOK 18120 ⟨41, 2^20, 35, 1023, 1, 0⟩ := by native_decide
private theorem single_check : Compact.RowOK 18120 ⟨53, 4536, 35, 1023, 1, 0⟩ := by native_decide
theorem row_ok (g : SlotEvent) : Compact.RowOK p (row g) := by
  rw [p_eq]
  rcases g with ⟨e,k⟩|m
  · rcases e with ⟨s,a⟩|⟨s,ab⟩
    · exact single_check
    · by_cases hh : 40 < strongMT ab.val.1 + strongMT ab.val.2
      · simpa only [row, if_pos hh] using joint_high_check
      · simpa only [row, if_neg hh] using joint_low_check
  · exact single_check

private theorem slot_card : Fintype.card SlotEvent ≤ 400000000 :=
  compact_slot_card

def cost : ℕ := Fintype.card SlotEvent

private theorem strict_aux (X Y : ℕ) (hx : 2^256 ≤ X) (hy : Y ≤ 400000000) :
    1327104 * 15 * 2^25 + X * Y < X * 15 * 2^25 := by
  have ha : 1327104 * 15 * 2^25 < 2^256 := by norm_num
  have hb : 400000000 + 1 ≤ 15 * 2^25 := by norm_num
  calc
    _ < X + X * Y := Nat.add_lt_add_right (ha.trans_le hx) _
    _ ≤ X + X * 400000000 := Nat.add_le_add_left (Nat.mul_le_mul_left X hy) _
    _ = X * (400000000 + 1) := by ring
    _ ≤ X * (15 * 2^25) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

private theorem strict_for (q : ℕ) (hq : 256 ≤ q) :
    1327104 * 15 * Compact.scale + 2^q * cost < 2^q * 15 * Compact.scale := by
  have hp : (2:ℕ)^256 ≤ 2^q := Nat.pow_le_pow_right (by decide) hq
  have hh := strict_aux (2^q) (Fintype.card SlotEvent) hp slot_card
  exact hh

theorem strict : 1327104 * 15 * Compact.scale + 2^p * cost < 2^p * 15 * Compact.scale :=
  strict_for p (by rw [p_eq]; decide)

private theorem generic_sum {α : Type} [Fintype α] :
    (∑ _ : α, (1:ℕ)) = Fintype.card α := by simp

theorem sum_cost : (∑ g : SlotEvent, (row g).c) = cost := by
  classical
  have h (g : SlotEvent) : (row g).c = 1 := by
    rcases g with ⟨e,k⟩|m
    · rcases e with ⟨s,a⟩|⟨s,ab⟩
      · rfl
      · by_cases hh : 40 < strongMT ab.val.1 + strongMT ab.val.2 <;>
          simp only [row, hh, ↓reduceIte]
    · rfl
  simp_rw [h]
  exact generic_sum

end
end GrahamR.CompactData
