import Graham.TailNormalization
import Graham.TwoLayer

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Graham

def tailColour {p : ℕ} (co : WordCoordinates p)
    (χ : Vertex (after p 3) → Vertex (after p 3) → Bool)
    (s : ChoiceWords p) (v : TailPick) (x y : Vertex p) : Tail → Tail → Bool :=
  fun u w => χ (co.assemble (tailPoint s v x u)) (co.assemble (tailPoint s v y w))

theorem tailColour_stable {p : ℕ} (co : WordCoordinates p)
    (χ : Vertex (after p 3) → Vertex (after p 3) → Bool)
    (s : ChoiceWords p) (hs : StableWords co χ s) (v : TailPick) (x y : Vertex p) :
    ∀ u w u' w', diff u w = diff u' w' →
      tailColour co χ s v x y u w = tailColour co χ s v x y u' w' :=
  fun _ _ _ _ h => tailPoint_stable hs v x y _ _ _ _ h

/-- Picks which agree on the first two axes and on the zero side of
    the last axis give the same physical common face. -/
theorem tailPoint_face {p : ℕ} (s : ChoiceWords p) (v w : TailPick)
    (h : ∀ i : Fin 3, i ≠ 2 → ∀ b, v i b = w i b)
    (h2 : v 2 false = w 2 false) (x : Vertex p) (u : Tail) (hu : u 2 = false) :
    tailPoint s v x u = tailPoint s w x u := by
  unfold tailPoint chosen
  congr 1
  funext i
  change s i (v i (u i)) = s i (w i (u i))
  by_cases hi : i = 2
  · subst i
    rw [hu, h2]
  · rw [h i hi]

theorem tailColour_face {p : ℕ} (co : WordCoordinates p)
    (χ : Vertex (after p 3) → Vertex (after p 3) → Bool)
    (s : ChoiceWords p) (v w : TailPick)
    (h : ∀ i : Fin 3, i ≠ 2 → ∀ b, v i b = w i b)
    (h2 : v 2 false = w 2 false) (x y : Vertex p) (u z : Tail)
    (hu : u 2 = false) (hz : z 2 = false) :
    tailColour co χ s v x y u z = tailColour co χ s w x y u z := by
  unfold tailColour
  rw [tailPoint_face s v w h h2 x u hu, tailPoint_face s v w h h2 y z hz]

/-- Opposite normalization of two samples with a common physical face
    produces the complemented, transposed shared-face relation. -/
theorem sharedFace_of_agree {C D : Tail → Tail → Bool}
    (h : ∀ u v, u 2 = false → v 2 = false → C u v = D u v) :
    SharedFace (edgeSample C) (edgeSample (swappedColour D)) := by
  intro u v
  rw [edgeSample_face, edgeSample_face]
  have hh : ∀ i j : Fin 3,
      let d := triple ((i.val : ℤ)-1) ((j.val : ℤ)-1) 0
      let e := triple ((j.val : ℤ)-1) ((i.val : ℤ)-1) 0
      (minusTail d) 2 = false ∧ (plusTail d) 2 = false ∧
      swapTail (minusTail e) = minusTail d ∧
      swapTail (plusTail e) = plusTail d := by native_decide
  have ht := hh u v
  simp only [swappedColour, ht.2.2.1, ht.2.2.2, Bool.not_not]
  exact h _ _ ht.1 ht.2.1

theorem tailColour_sharedFace {p : ℕ} (co : WordCoordinates p)
    (χ : Vertex (after p 3) → Vertex (after p 3) → Bool)
    (s : ChoiceWords p) (v w : TailPick)
    (h : ∀ i : Fin 3, i ≠ 2 → ∀ b, v i b = w i b)
    (h2 : v 2 false = w 2 false) (x y : Vertex p) :
    SharedFace (edgeSample (tailColour co χ s v x y))
      (edgeSample (swappedColour (tailColour co χ s w x y))) :=
  sharedFace_of_agree (tailColour_face co χ s v w h h2 x y)

end Graham
