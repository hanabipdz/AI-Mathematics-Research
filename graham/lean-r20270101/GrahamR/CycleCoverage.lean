import GrahamR.CycleData
import Graham.RawExhaustive

namespace GrahamR
open Graham
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Every normalized internal code is either in the cycle list or has
    an explicit monochromatic rectangle internal to one layer. -/
theorem cycle_coverage : ∀ k : Fin 1024,
    (∃ a : CycleNode, cycleCode a = 1 + 8 * k.val) ∨
      baseObstruction (1024 + k.val) = true := by
  native_decide

theorem cycle_of_good {g : ℕ} {x : Profile}
    (hg : 1024 ≤ g) (hg' : g < 2048) (hx : GoodProfile g x) :
    ∃ a : CycleNode, cycleCode a = 1 + 8 * (g-1024) := by
  let k : Fin 1024 := ⟨g-1024, by omega⟩
  have he : 1024 + k.val = g := by dsimp [k]; omega
  rcases cycle_coverage k with ha|hb
  · exact ha
  · rw [he] at hb
    exact (baseObstruction_sound hb x hx).elim

end GrahamR
