import Graham.Geometry

noncomputable section
open scoped BigOperators
namespace Graham

def blockLength (p : ℕ) (i : Fin 3) : ℕ :=
  blockSize i.val (after p i.val)

/-- An identification with the actual coordinates, preserving rectangles. -/
structure WordCoordinates (p : ℕ) where
  assemble : Words p (blockLength p) ≃ Vertex (after p 3)
  rect_lift : ∀ a b c d : Words p (blockLength p),
    (∀ i : Fin p, bitZ (a.1 i) + bitZ (b.1 i) = bitZ (c.1 i) + bitZ (d.1 i)) →
    (∀ j i, bitZ (a.2 j i) + bitZ (b.2 j i) = bitZ (c.2 j i) + bitZ (d.2 j i)) →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    Rect (assemble a) (assemble b) (assemble c) (assemble d)


def coordinateIndex (p : ℕ) :
    (Fin p ⊕ (Σ i : Fin 3, Fin (blockLength p i))) ≃ Fin (after p 3) := by
  apply Fintype.equivFinOfCardEq
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fin.sum_univ_three, blockLength, after]
  change p + (blockSize 0 p + blockSize 1 (p + blockSize 0 p) +
    blockSize 2 (p + blockSize 0 p + blockSize 1 (p + blockSize 0 p))) = _
  omega

def assembleEquiv (p : ℕ) : Words p (blockLength p) ≃ Vertex (after p 3) where
  toFun a k := Sum.elim a.1 (fun ij => a.2 ij.1 ij.2) ((coordinateIndex p).symm k)
  invFun v := (fun i => v (coordinateIndex p (.inl i)),
    fun i j => v (coordinateIndex p (.inr ⟨i,j⟩)))
  left_inv a := by
    apply Prod.ext
    · funext i
      simp
    · funext i j
      simp
  right_inv v := by
    funext k
    obtain ⟨x,rfl⟩ := (coordinateIndex p).surjective k
    cases x with
    | inl i => simp
    | inr ij => cases ij; simp

theorem wordCoordinates_exist (p : ℕ) : Nonempty (WordCoordinates p) := by
  classical
  refine ⟨⟨assembleEquiv p, ?_⟩⟩
  intro a b c d h₁ h₂ hab hac had hbc hbd hcd
  have hi := (assembleEquiv p).injective
  refine ⟨fun h => hab (hi h), fun h => hac (hi h), fun h => had (hi h),
    fun h => hbc (hi h), fun h => hbd (hi h), fun h => hcd (hi h), ?_⟩
  intro k
  obtain ⟨x,rfl⟩ := (coordinateIndex p).surjective k
  cases x with
  | inl i => simpa [assembleEquiv] using h₁ i
  | inr ij => cases ij with
    | mk i j => simpa [assembleEquiv] using h₂ i j

end Graham
