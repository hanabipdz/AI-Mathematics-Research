import GrahamR.WalkFaces
import GrahamR.CycleCoverage

namespace GrahamR
open Graham
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def faceIndex : Fin 2 → Fin 13 := ![3,4]
def faceMinus (i : Fin 2) : Tail := minusTail (baseDirs.getD (faceIndex i).val 0)
def facePlus (i : Fin 2) : Tail := plusTail (baseDirs.getD (faceIndex i).val 0)
def rawCode (g : ℕ) : ℕ := 1 + 8 * (g-1024)

theorem face_tails : ∀ i : Fin 2,
    faceMinus i ≠ facePlus i ∧ faceMinus i 2 = false ∧ facePlus i 2 = false ∧
      swapLast (faceMinus i) ≠ swapLast (facePlus i) ∧
      swapTail (faceMinus i) ≠ swapTail (facePlus i) := by
  native_decide

/-- The two common-face bits are preserved by the indicated coordinate
    permutations. The check covers every normalized internal table. -/
theorem face_bit_tables : ∀ (k : Fin 1024) (i : Fin 2),
    baseColor (1024+k.val) (diff (swapLast (faceMinus i)) (swapLast (facePlus i))) =
        (cycleSwapRaw (1+8*k.val)).testBit (faceIndex i).val ∧
    baseColor (1024+k.val) (diff (swapTail (faceMinus i)) (swapTail (facePlus i))) =
        (1+8*k.val).testBit (faceIndex i).val := by
  native_decide

theorem face_bits_opposite (F : Labels → Labels → Bool) (ha : LabelAlignment F)
    (e : EdgeChoices) (j : Fin 6) (g h : ℕ)
    (hg : 1024 ≤ g) (hh : 1024 ≤ h) (hg' : g < 2048) (hh' : h < 2048)
    (hj : ∀ u v, u ≠ v → walkColour F e j u v = baseColor g (diff u v))
    (hk : ∀ u v, u ≠ v → walkColour F e (j+1) u v = baseColor h (diff u v))
    (i : Fin 2) :
    (cycleSwapRaw (rawCode g)).testBit (faceIndex i).val =
      !((rawCode h).testBit (faceIndex i).val) := by
  let a : Fin 1024 := ⟨g-1024, by omega⟩
  let b : Fin 1024 := ⟨h-1024, by omega⟩
  have hga : 1024+a.val = g := by dsimp [a]; omega
  have hhb : 1024+b.val = h := by dsimp [b]; omega
  have h₁ := (face_bit_tables a i).1
  have h₂ := (face_bit_tables b i).2
  rw [hga] at h₁
  rw [hhb] at h₂
  have hf := walkColour_face F ha e j (faceMinus i) (facePlus i)
    (face_tails i).2.1 (face_tails i).2.2.1
  rw [hj _ _ (face_tails i).2.2.2.1, hk _ _ (face_tails i).2.2.2.2,
    h₁, h₂] at hf
  exact hf

end GrahamR
