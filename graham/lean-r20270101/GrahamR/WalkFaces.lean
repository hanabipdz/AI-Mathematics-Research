import GrahamR.WalkNormalization

namespace GrahamR
open Graham
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def swapLast (u : Tail) : Tail := ![u 0, u 2, u 1]

def port (j : Fin 6) (u : Tail) (i : Fin 3) : Bool := u (walkLocal j i)

/-- On the common face the two readings either use the same physical
    oriented edge or use equal endpoints in both readings. -/
theorem walk_face_ports : ∀ (j : Fin 6) (u v : Tail) (i : Fin 3),
    u 2 = false → v 2 = false →
    (walkPattern j i = walkPattern (j+1) i ∧
      port j (swapLast u) i = port (j+1) (swapTail u) i ∧
      port j (swapLast v) i = port (j+1) (swapTail v) i) ∨
    (port j (swapLast u) i = port j (swapLast v) i ∧
      port (j+1) (swapTail u) i = port (j+1) (swapTail v) i) := by
  native_decide

theorem walk_flip_next : ∀ j : Fin 6,
    decide ((j+1).val % 2 = 1) = !(decide (j.val % 2 = 1)) := by decide

theorem recolor_opposite (b c : Bool) : recolor b c = !(recolor (!b) c) := by
  cases b <;> cases c <;> rfl

theorem walkColour_face (F : Labels → Labels → Bool) (ha : LabelAlignment F)
    (e : EdgeChoices) (j : Fin 6) (u v : Tail) (hu : u 2 = false) (hv : v 2 = false) :
    walkColour F e j (swapLast u) (swapLast v) =
      !(walkColour F e (j+1) (swapTail u) (swapTail v)) := by
  have hh : F (walkPicked e j (swapLast u)) (walkPicked e j (swapLast v)) =
      F (walkPicked e (j+1) (swapTail u)) (walkPicked e (j+1) (swapTail v)) := by
    apply ha
    intro i
    rcases walk_face_ports j u v i hu hv with h|h
    · right
      constructor
      · change (if port j (swapLast u) i then _ else _) =
          (if port (j+1) (swapTail u) i then _ else _)
        rw [h.1, h.2.1]
      · change (if port j (swapLast v) i then _ else _) =
          (if port (j+1) (swapTail v) i then _ else _)
        rw [h.1, h.2.2]
    · left
      constructor
      · change (if port j (swapLast u) i then _ else _) =
          (if port j (swapLast v) i then _ else _)
        rw [h.1]
      · change (if port (j+1) (swapTail u) i then _ else _) =
          (if port (j+1) (swapTail v) i then _ else _)
        rw [h.2]
  unfold walkColour
  rw [walk_flip_next, ← hh]
  exact recolor_opposite _ _

end GrahamR
