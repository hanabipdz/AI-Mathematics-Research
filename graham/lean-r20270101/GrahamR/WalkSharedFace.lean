import GrahamR.WalkFaces

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exchange the two exposed axes in the departing profile. -/
def departingColour (F : Labels → Labels → Bool) (e : EdgeChoices) (j : Fin 6) :
    Tail → Tail → Bool :=
  fun u v => walkColour F e j (swapLast u) (swapLast v)

/-- The departing and entering samples have opposite transposed faces. -/
theorem walk_sharedFace (F : Labels → Labels → Bool) (ha : LabelAlignment F)
    (e : EdgeChoices) (j : Fin 6) :
    SharedFace (edgeSample (departingColour F e j)) (edgeSample (walkColour F e (j+1))) := by
  intro u v
  rw [edgeSample_face, edgeSample_face]
  let d := triple ((u.val : ℤ)-1) ((v.val : ℤ)-1) 0
  let d' := triple ((v.val : ℤ)-1) ((u.val : ℤ)-1) 0
  have ht : ∀ i k : Fin 3,
      let a := triple ((i.val : ℤ)-1) ((k.val : ℤ)-1) 0
      let b := triple ((k.val : ℤ)-1) ((i.val : ℤ)-1) 0
      (minusTail a) 2 = false ∧ (plusTail a) 2 = false ∧
      swapTail (minusTail a) = minusTail b ∧ swapTail (plusTail a) = plusTail b := by
    native_decide
  have hh := ht u v
  change (minusTail d) 2 = false ∧ (plusTail d) 2 = false ∧
    swapTail (minusTail d) = minusTail d' ∧ swapTail (plusTail d) = plusTail d' at hh
  have he := walkColour_face F ha e j (minusTail d) (plusTail d) hh.1 hh.2.1
  rw [hh.2.2.1, hh.2.2.2] at he
  exact he

end GrahamR
