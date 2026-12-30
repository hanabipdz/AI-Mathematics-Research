import Graham.FurukawaEdges

namespace GrahamFurukawa
open Graham

def direction (x y : Word 6) : Fin 6 → ℤ :=
  fun i => bitZ (y i) - bitZ (x i)

theorem bits_of_diff (a b c d : Bool)
    (h : bitZ b - bitZ a = bitZ d - bitZ c) :
    (a ≠ b → c = a ∧ d = b) ∧ (a = b → c = d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [bitZ]

theorem direction_parallel {x y x' y' : Word 6}
    (h : direction x y = direction x' y') :
    (∀ i, x i ≠ y i → x' i = x i ∧ y' i = y i) ∧
    (∀ i, x i = y i → x' i = y' i) := by
  constructor
  · intro i
    exact (bits_of_diff _ _ _ _ (congrFun h i)).1
  · intro i
    exact (bits_of_diff _ _ _ _ (congrFun h i)).2

theorem direction_eq_of_parallel {x y x' y' : Word 6}
    (hd : ∀ i, x i ≠ y i → x' i = x i ∧ y' i = y i)
    (he : ∀ i, x i = y i → x' i = y' i) :
    direction x y = direction x' y' := by
  funext i
  by_cases h : x i = y i
  · have hh := he i h
    simp only [direction, h, hh, sub_self]
  · obtain ⟨hx,hy⟩ := hd i h
    simp only [direction, hx, hy]

theorem direction_swap (x y : Word 6) :
    direction y x = - direction x y := by
  funext i
  simp [direction, Pi.neg_apply]

/-- Equality of oriented directions, up to simultaneous reversal of an edge. -/
def SameDirection (x y x' y' : Word 6) : Prop :=
  direction x y = direction x' y' ∨ direction x y = - direction x' y'

theorem colour_of_sameDirection {χ : Word 6 → Word 6 → Bool}
    (hs : SymColor χ)
    (hp : ∀ x y x' y', (∀ i, x i ≠ y i → x' i = x i ∧ y' i = y i) →
      (∀ i, x i = y i → x' i = y' i) → χ x y = χ x' y')
    {x y x' y' : Word 6} (h : SameDirection x y x' y') :
    χ x y = χ x' y' := by
  have direct {a b c d : Word 6} (he : direction a b = direction c d) :
      χ a b = χ c d :=
    hp _ _ _ _ (direction_parallel he).1 (direction_parallel he).2
  rcases h with h | h
  · exact direct h
  · have hh : direction x y = direction y' x' := by
      rw [direction_swap x' y']
      exact h
    exact (direct hh).trans (hs _ _)

def DirectionSeed : Prop :=
  ∀ χ : Word 6 → Word 6 → Bool, SymColor χ →
    (∀ x y x' y', SameDirection x y x' y' → χ x y = χ x' y') → HasMonoRect χ

theorem parallelSeed_iff_directionSeed : ParallelSeed ↔ DirectionSeed := by
  constructor
  · intro hs χ hc hp
    apply hs χ hc
    intro x y x' y' hd he
    exact hp _ _ _ _ (Or.inl (direction_eq_of_parallel hd he))
  · intro hs χ hc hp
    apply hs χ hc
    intro x y x' y' h
    exact colour_of_sameDirection hc hp h

end GrahamFurukawa

#print axioms GrahamFurukawa.parallelSeed_iff_directionSeed
