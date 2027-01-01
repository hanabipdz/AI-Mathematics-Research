import GrahamR.FaceBits

namespace GrahamR
open Graham
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem mask24_bit (i : ℕ) : (24 : ℕ).testBit i = decide (i = 3 ∨ i = 4) := by
  by_cases hi : i < 5
  · have hh : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hh with h|h|h|h|h <;> subst i <;> decide
  · have hp : 24 < 2^i :=
      (by decide : 24 < 2^5).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega))
    rw [Nat.testBit_lt_two_pow hp]
    simp [show i ≠ 3 by omega, show i ≠ 4 by omega]

theorem mask24_eq (x y : ℕ) (h3 : x.testBit 3 = !(y.testBit 3))
    (h4 : x.testBit 4 = !(y.testBit 4)) : ((x ^^^ y) &&& 24) = 24 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_xor, mask24_bit]
  by_cases h : i = 3
  · subst i
    cases hx : x.testBit 3 <;> cases hy : y.testBit 3 <;> simp_all
  · by_cases h' : i = 4
    · subst i
      cases hx : x.testBit 4 <;> cases hy : y.testBit 4 <;> simp_all
    · simp [h, h']

theorem cycle_rule_of_face (a b : CycleNode)
    (hf : ∀ i : Fin 2, (cycleSwapRaw (cycleCode a)).testBit (faceIndex i).val =
      !((cycleCode b).testBit (faceIndex i).val))
    (hp : cycleBlockedPair (cycleSwap a) b = false)
    (ha : cycleBlockedSingle (cycleSwap a) = false)
    (hb : cycleBlockedSingle b = false) : cycleRule a b = true := by
  have hm := mask24_eq (cycleSwapRaw (cycleCode a)) (cycleCode b) (hf 0) (hf 1)
  simp only [cycleRule, cycle_swap_spec, hm, beq_self_eq_true, hp, ha, hb,
    Bool.not_false, Bool.and_self]

/-- The face relation forces the graph transition unless an event is
    already covered by a blocked pair or a blocked endpoint. -/
theorem walk_cycle_rule (F : Labels → Labels → Bool) (ht : LabelAlignment F)
    (e : EdgeChoices) (j : Fin 6) (g h : ℕ)
    (hg : 1024 ≤ g) (hh : 1024 ≤ h) (hg' : g < 2048) (hh' : h < 2048)
    (hj : ∀ u v, u ≠ v → walkColour F e j u v = baseColor g (diff u v))
    (hk : ∀ u v, u ≠ v → walkColour F e (j+1) u v = baseColor h (diff u v))
    (a b : CycleNode) (ha : cycleCode a = rawCode g) (hb : cycleCode b = rawCode h)
    (hp : cycleBlockedPair (cycleSwap a) b = false)
    (h0 : cycleBlockedSingle (cycleSwap a) = false) (h1 : cycleBlockedSingle b = false) :
    cycleRule a b = true := by
  apply cycle_rule_of_face a b _ hp h0 h1
  intro i
  rw [ha, hb]
  exact face_bits_opposite F ht e j g h hg hh hg' hh' hj hk i

end GrahamR
