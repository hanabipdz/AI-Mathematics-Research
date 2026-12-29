import Graham.PairedTailColours

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Graham

/-- The horizontal profile of the four-cube is the sample of the
    corresponding physical tail colouring. -/
theorem extractedProfile_twoLayer {p : ℕ} (co : WordCoordinates p)
    (χ : Vertex (after p 3) → Vertex (after p 3) → Bool)
    (s : ChoiceWords p) (v : TailPick) (x y : Vertex p) :
    extractedProfile χ (twoLayer co s v x y) =
      edgeSample (tailColour co χ s v x y) := by
  funext i
  simp only [extractedProfile, twoLayer_layerVertex, Bool.false_eq_true,
    ↓reduceIte, edgeSample, tailColour]

/-- Compatible picks identify the physical common face even when the
    remaining tail axis is chosen differently. -/
theorem twoLayer_sharedFace {p : ℕ} (co : WordCoordinates p)
    (χ : Vertex (after p 3) → Vertex (after p 3) → Bool)
    (s : ChoiceWords p) (v w : TailPick)
    (h : ∀ i : Fin 3, i ≠ 2 → ∀ b, v i b = w i b)
    (h2 : v 2 false = w 2 false) (x y : Vertex p) :
    SharedFace (extractedProfile χ (twoLayer co s v x y))
      (edgeSample (swappedColour (tailColour co χ s w x y))) := by
  rw [extractedProfile_twoLayer]
  exact tailColour_sharedFace co χ s v w h h2 x y

end Graham
