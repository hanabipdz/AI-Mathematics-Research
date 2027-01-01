import GrahamR.PhysicalJointFaces

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def nodeBase (c : CycleNode) : ℕ := 1024 + (cycleCode c - 1) / 8

theorem nodeBase_ge (c : CycleNode) : 1024 ≤ nodeBase c := by
  unfold nodeBase
  omega

theorem nodeBase_code : ∀ c : CycleNode, rawCode (nodeBase c) = cycleCode c := by
  native_decide

/-- Swapping the departing coordinates reverses the cycle-code swap. -/
theorem nodeBase_swap_table : ∀ (c : CycleNode) (a b : Tail),
    baseColor (nodeBase (cycleSwap c)) (diff (swapLast a) (swapLast b)) =
      baseColor (nodeBase c) (diff a b) := by
  native_decide

end GrahamR
