import GrahamR.Blocks
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace GrahamR
open scoped BigOperators
set_option maxHeartbeats 8000000

/-- Six colour patterns in cyclic order. -/
def walkPattern : Fin 6 → Fin 3 → Bool :=
  ![![true,false,false], ![true,false,true], ![false,false,true],
    ![false,true,true], ![false,true,false], ![true,true,false]]

/-- A value in Fin 5 represents an edge count from 1 through 5. -/
def walkWeight (z : Fin 3 → Fin 5) (j : Fin 6) : ℕ :=
  ∏ i : Fin 3, if walkPattern j i then (z i).val+1 else 5-(z i).val

def patternWeight (m : Fin 64) (z : Fin 3 → Fin 5) : ℕ :=
  ∑ j : Fin 6, if m.val.testBit j.val then walkWeight z j else 0

def maskOf (f : Fin 6 → Bool) : Fin 64 :=
  ⟨(if f 0 then 1 else 0) + (if f 1 then 2 else 0) +
    (if f 2 then 4 else 0) + (if f 3 then 8 else 0) +
    (if f 4 then 16 else 0) + (if f 5 then 32 else 0), by
      split_ifs <;> omega⟩

theorem maskOf_bit : ∀ f j, (maskOf f).val.testBit j.val = f j := by
  native_decide

/-- Union of the rows whose indices are set in the input bitset. -/
def advanceAux (adj : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => advanceAux adj s k ||| (if s.testBit k then adj k else 0)

theorem advanceAux_sound (adj : ℕ → ℕ) (s n a b : ℕ)
    (ha : a < n) (hs : s.testBit a = true) (he : (adj a).testBit b = true) :
    (advanceAux adj s n).testBit b = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [advanceAux, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : a = n
    · subst a
      exact Or.inr (by simp [hs, he])
    · exact Or.inl (ih (by omega))

def advance {n : ℕ} (adj : ℕ → ℕ) (s : ℕ) : ℕ := advanceAux adj s n

theorem advance_sound {n : ℕ} (adj : ℕ → ℕ) (s : ℕ) (a b : Fin n)
    (hs : s.testBit a.val = true) (he : (adj a.val).testBit b.val = true) :
    (advance (n := n) adj s).testBit b.val = true :=
  advanceAux_sound adj s n a.val b.val a.isLt hs he

def gate (on off : ℕ) (flag : Bool) : ℕ := if flag then on else off

def walkStep {n : ℕ} (adj : ℕ → ℕ) (on off : ℕ) (m : Fin 64)
    (s : ℕ) (j : Fin 6) : ℕ :=
  advance (n := n) adj s &&& gate on off (m.val.testBit j.val)

theorem walkStep_sound {n : ℕ} (adj : ℕ → ℕ) (mark : Fin n → Bool)
    (on off : ℕ) (hon : ∀ a, on.testBit a.val = mark a)
    (hoff : ∀ a, off.testBit a.val = !mark a)
    (m : Fin 64) (s : ℕ) (j : Fin 6) (a b : Fin n)
    (hs : s.testBit a.val = true) (he : (adj a.val).testBit b.val = true)
    (hm : m.val.testBit j.val = mark b) :
    (walkStep (n := n) adj on off m s j).testBit b.val = true := by
  unfold walkStep
  rw [Nat.testBit_and, Bool.and_eq_true]
  refine ⟨advance_sound adj s a b hs he, ?_⟩
  cases h : mark b <;> simp [gate, hm, h, hon, hoff]

def walkReach {n : ℕ} (adj : ℕ → ℕ) (on off : ℕ) (m : Fin 64)
    (a : Fin n) : ℕ :=
  let step := walkStep (n := n) adj on off m
  step (step (step (step (step (2^a.val) 1) 2) 3) 4) 5

def walkCloses {n : ℕ} (adj : ℕ → ℕ) (on off : ℕ) (mark : Fin n → Bool)
    (m : Fin 64) (a : Fin n) : Bool :=
  (m.val.testBit 0 == mark a) &&
    ((advance (n := n) adj (walkReach adj on off m a)).testBit a.val)

/-- A physical closed walk gives a reachable mask. Repeated vertices are allowed. -/
theorem walkCloses_sound {n : ℕ} (adj : ℕ → ℕ) (mark : Fin n → Bool)
    (on off : ℕ) (hon : ∀ a, on.testBit a.val = mark a)
    (hoff : ∀ a, off.testBit a.val = !mark a)
    (v : Fin 6 → Fin n) (m : Fin 64)
    (hm : ∀ j, m.val.testBit j.val = mark (v j))
    (he : ∀ j : Fin 6, (adj (v j).val).testBit (v (j+1)).val = true) :
    walkCloses adj on off mark m (v 0) = true := by
  have h0 : (2^(v 0).val : ℕ).testBit (v 0).val = true := by
    simp [Nat.testBit_two_pow]
  have h1 := walkStep_sound adj mark on off hon hoff m _ 1 (v 0) (v 1) h0 (he 0) (hm 1)
  have h2 := walkStep_sound adj mark on off hon hoff m _ 2 (v 1) (v 2) h1 (he 1) (hm 2)
  have h3 := walkStep_sound adj mark on off hon hoff m _ 3 (v 2) (v 3) h2 (he 2) (hm 3)
  have h4 := walkStep_sound adj mark on off hon hoff m _ 4 (v 3) (v 4) h3 (he 3) (hm 4)
  have h5 := walkStep_sound adj mark on off hon hoff m _ 5 (v 4) (v 5) h4 (he 4) (hm 5)
  have h6 := advance_sound adj _ (v 5) (v 0) h5 (he 5)
  simp only [walkCloses, Bool.and_eq_true, beq_iff_eq]
  exact ⟨hm 0, h6⟩

/-- A finite certificate can rule out all low-weight reachable masks. -/
theorem walk_weight_of_check {n : ℕ} (adj : ℕ → ℕ) (mark : Fin n → Bool)
    (on off : ℕ) (hon : ∀ a, on.testBit a.val = mark a)
    (hoff : ∀ a, off.testBit a.val = !mark a)
    (hc : ∀ m : Fin 64, (∀ z, 15 ≤ patternWeight m z) ∨
      (∀ a : Fin n, walkCloses adj on off mark m a = false))
    (v : Fin 6 → Fin n)
    (he : ∀ j : Fin 6, (adj (v j).val).testBit (v (j+1)).val = true)
    (z : Fin 3 → Fin 5) :
    15 ≤ ∑ j : Fin 6, if mark (v j) then walkWeight z j else 0 := by
  let m := maskOf (fun j => mark (v j))
  have hm : ∀ j, m.val.testBit j.val = mark (v j) := maskOf_bit _ 
  have hclose := walkCloses_sound adj mark on off hon hoff v m hm he
  rcases hc m with hg|hb
  · have hh := hg z
    simpa only [patternWeight, hm] using hh
  · rw [hb (v 0)] at hclose
    contradiction

end GrahamR
