import Graham.Coordinates

namespace Graham

def arity (i : Fin 3) : ℕ := if i = 0 then 2 else 4
abbrev ChoiceWords (p : ℕ) := (i : Fin 3) → Fin (arity i) → Vertex (blockLength p i)

def chosen {p : ℕ} (s : ChoiceWords p) (x : Vertex p)
    (a : (i : Fin 3) → Fin (arity i)) : Words p (blockLength p) :=
  (x, fun i => s i (a i))

def StableWords {p : ℕ} (co : WordCoordinates p)
    (χ : Vertex (after p 3) → Vertex (after p 3) → Bool)
    (s : ChoiceWords p) : Prop :=
  (∀ i, Function.Injective (s i)) ∧
  (∀ i : Fin 3, i ≠ 0 → ∃ a b c d : Fin (arity i),
    Rect (s i a) (s i b) (s i c) (s i d)) ∧
  ∀ (x y : Vertex p) (a b a' b' : (i : Fin 3) → Fin (arity i)),
    (∀ i, (a i = b i ∧ a' i = b' i) ∨ (a i = a' i ∧ b i = b' i)) →
    χ (co.assemble (chosen s x a)) (co.assemble (chosen s y b)) =
    χ (co.assemble (chosen s x a')) (co.assemble (chosen s y b'))


end Graham
