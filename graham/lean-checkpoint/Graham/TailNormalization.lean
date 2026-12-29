import Graham.InternalTables
import Graham.Faces

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Graham

def swapTail (u : Tail) : Tail := ![u 1, u 0, u 2]

theorem swapTail_involutive : Function.Involutive swapTail := by
  intro u
  funext i
  fin_cases i <;> rfl

theorem diff_swapTail (u v : Tail) :
    diff (swapTail u) (swapTail v) = ![diff u v 1, diff u v 0, diff u v 2] := by
  funext i
  fin_cases i <;> rfl

def swappedColour (C : Tail → Tail → Bool) : Tail → Tail → Bool :=
  fun u v => !(C (swapTail u) (swapTail v))

theorem swappedColour_symm {C : Tail → Tail → Bool}
    (hs : ∀ u v, C u v = C v u) : ∀ u v, swappedColour C u v = swappedColour C v u := by
  intro u v
  exact congrArg Bool.not (hs _ _)

theorem swappedColour_stable {C : Tail → Tail → Bool}
    (hd : ∀ u v w z, diff u v = diff w z → C u v = C w z) :
    ∀ u v w z, diff u v = diff w z → swappedColour C u v = swappedColour C w z := by
  intro u v w z h
  apply congrArg Bool.not
  apply hd
  rw [diff_swapTail, diff_swapTail, h]

theorem swappedColour_units (C : Tail → Tail → Bool) :
    sampleBase (swappedColour C) 0 = !(sampleBase C 1) ∧
    sampleBase (swappedColour C) 1 = !(sampleBase C 0) ∧
    sampleBase (swappedColour C) 2 = !(sampleBase C 2) := by
  have h : ∀ i : Fin 3,
      swapTail (minusTail (baseDirs.getD i.val 0)) =
        minusTail (baseDirs.getD ((![1,0,2] : Fin 3 → Fin 13) i).val 0) ∧
      swapTail (plusTail (baseDirs.getD i.val 0)) =
        plusTail (baseDirs.getD ((![1,0,2] : Fin 3 → Fin 13) i).val 0) := by
    native_decide
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  change swapTail _ = _ ∧ swapTail _ = _ at h0 h1 h2
  simp only [sampleBase, swappedColour]
  exact ⟨congrArg Bool.not (congrArg₂ C h0.1 h0.2),
    congrArg Bool.not (congrArg₂ C h1.1 h1.2),
    congrArg Bool.not (congrArg₂ C h2.1 h2.2)⟩

def edgeSample (C : Tail → Tail → Bool) : Profile := fun i =>
  C (minusTail (tailDirs.getD i.val 0)) (plusTail (tailDirs.getD i.val 0))

theorem edgeSample_at {C : Tail → Tail → Bool}
    (hd : ∀ u v w z, diff u v = diff w z → C u v = C w z) (u v : Tail) :
    profileBit (edgeSample C) (diff u v) = C u v := by
  have hi := index_canonical u v
  simp only [profileBit, hi.1, dite_true, edgeSample, hi.2]
  exact hd _ _ _ _ (diff_canonical u v)

theorem edgeSample_face (C : Tail → Tail → Bool) (u v : Fin 3) :
    commonFace (edgeSample C) ((u.val : ℤ)-1) ((v.val : ℤ)-1) =
      C (minusTail (triple ((u.val : ℤ)-1) ((v.val : ℤ)-1) 0))
        (plusTail (triple ((u.val : ℤ)-1) ((v.val : ℤ)-1) 0)) := by
  have h : ∀ i j : Fin 3,
      let d := triple ((i.val : ℤ)-1) ((j.val : ℤ)-1) 0
      dirIndex d < 27 ∧ tailDirs.getD (dirIndex d) 0 = d := by native_decide
  have hh := h u v
  simp only [commonFace, profileBit, hh.1, dite_true, edgeSample, hh.2]

/-- The two exchanged and complemented tails agree on their common face. -/
theorem sharedFace_edgeSample (C : Tail → Tail → Bool) :
    SharedFace (edgeSample C) (edgeSample (swappedColour C)) := by
  intro u v
  rw [edgeSample_face, edgeSample_face]
  have h : ∀ i j : Fin 3,
      let d := triple ((i.val : ℤ)-1) ((j.val : ℤ)-1) 0
      let e := triple ((j.val : ℤ)-1) ((i.val : ℤ)-1) 0
      swapTail (minusTail e) = minusTail d ∧
        swapTail (plusTail e) = plusTail d := by native_decide
  have hh := h u v
  simp only [swappedColour, hh.1, hh.2, Bool.not_not]

end Graham
