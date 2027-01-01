import GrahamR.Weights
import GrahamR.WalkRule

namespace GrahamR
set_option maxHeartbeats 4000000

def BlockedStep (a b : CycleNode) : Prop :=
  cycleBlockedPair (cycleSwap a) b = true ∨
  cycleBlockedSingle (cycleSwap a) = true ∨ cycleBlockedSingle b = true

theorem rule_of_clear (a b : CycleNode)
    (hf : ∀ i : Fin 2, (cycleSwapRaw (cycleCode a)).testBit (faceIndex i).val =
      !((cycleCode b).testBit (faceIndex i).val))
    (hc : ¬ BlockedStep a b) : cycleRule a b = true := by
  have h0 : cycleBlockedPair (cycleSwap a) b = false := by
    cases h : cycleBlockedPair (cycleSwap a) b
    · rfl
    · exact (hc (Or.inl h)).elim
  have h1 : cycleBlockedSingle (cycleSwap a) = false := by
    cases h : cycleBlockedSingle (cycleSwap a)
    · rfl
    · exact (hc (Or.inr (Or.inl h))).elim
  have h2 : cycleBlockedSingle b = false := by
    cases h : cycleBlockedSingle b
    · rfl
    · exact (hc (Or.inr (Or.inr h))).elim
  exact cycle_rule_of_face a b hf h0 h1 h2

/-- A prefix is covered either by a blocked event or by enough distinct
    marked physical triples. The hypotheses isolate the geometric
    extraction of these two kinds of events. -/
theorem walk_covers (col : Fin 3 → Fin 6 → Bool) (hc : BothColours col)
    (mark : (j : Fin 6) → Triple col j → Bool)
    (v : Choices col → Fin 6 → CycleNode)
    (hf : ∀ q j (i : Fin 2), (cycleSwapRaw (cycleCode (v q j))).testBit
      (faceIndex i).val = !((cycleCode (v q (j+1))).testBit (faceIndex i).val))
    (hm : ∀ q j, cycleMark (v q j) = mark j ((choiceSplit col j) q).1)
    (N : ℕ)
    (blocked : (∃ q j, BlockedStep (v q j) (v q (j+1))) → 15 ≤ N)
    (marked : (∑ j : Fin 6, (Finset.univ.filter fun t => mark j t = true).card) ≤ N) :
    15 ≤ N := by
  classical
  by_cases hh : ∃ q j, BlockedStep (v q j) (v q (j+1))
  · exact blocked hh
  · have he (q : Choices col) (j : Fin 6) : cycleRule (v q j) (v q (j+1)) = true :=
      rule_of_clear _ _ (hf q j) (fun h => hh ⟨q,j,h⟩)
    exact (marked_count_of_cycle col hc mark v he hm).trans marked

end GrahamR
