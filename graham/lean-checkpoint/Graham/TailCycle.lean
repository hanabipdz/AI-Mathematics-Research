import Graham.Geometry

namespace Graham

def sixEdges (f : Fin 4 → Fin 4 → Bool) : Fin 6 → Bool :=
  ![f 0 1, f 0 2, f 0 3, f 1 3, f 2 3, f 1 2]

def cycleCorner : Fin 6 → Fin 4 := ![0,0,3,3,2,1]
def cycleLeft : Fin 6 → Fin 4 := ![1,2,0,1,3,2]
def cycleRight : Fin 6 → Fin 4 := ![2,3,1,2,1,0]

theorem sixEdges_transition (c : Fin 6 → Bool)
    (h : ∃ i j, c i ≠ c j) :
    ∃ i : Fin 6, c i = false ∧ c (i+1) = true := by
  have ht : ∀ d : Fin 6 → Bool,
      (∃ i j, d i ≠ d j) → ∃ i : Fin 6, d i = false ∧ d (i+1) = true := by
    decide
  exact ht c h

theorem sixEdges_nonconstant (f : Fin 4 → Fin 4 → Bool)
    (h : ¬ Mono f 0 1 2 3) : ∃ i j, sixEdges f i ≠ sixEdges f j := by
  by_contra! hn
  apply h
  exact ⟨hn 0 1, hn 0 2, hn 0 5, hn 0 3, hn 0 4⟩

theorem cycleCorner_distinct :
    ∀ i : Fin 6, cycleCorner i ≠ cycleLeft i ∧
      cycleCorner i ≠ cycleRight i ∧ cycleLeft i ≠ cycleRight i := by decide

theorem cycleCorner_colors (f : Fin 4 → Fin 4 → Bool)
    (hs : ∀ i j, f i j = f j i) (i : Fin 6) :
    f (cycleCorner i) (cycleLeft i) = sixEdges f i ∧
    f (cycleCorner i) (cycleRight i) = sixEdges f (i+1) := by
  fin_cases i <;> simp [cycleCorner, cycleLeft, cycleRight, sixEdges] <;>
    first | exact hs _ _ | constructor <;> first | rfl | exact hs _ _

theorem oriented_two_colours (f : Fin 4 → Fin 4 → Bool)
    (hs : ∀ i j, f i j = f j i) (hn : ¬ Mono f 0 1 2 3) :
    ∃ i : Fin 6, cycleCorner i ≠ cycleLeft i ∧
      cycleCorner i ≠ cycleRight i ∧ cycleLeft i ≠ cycleRight i ∧
      f (cycleCorner i) (cycleLeft i) = false ∧
      f (cycleCorner i) (cycleRight i) = true := by
  obtain ⟨i,h0,h1⟩ := sixEdges_transition (sixEdges f) (sixEdges_nonconstant f hn)
  have hc := cycleCorner_colors f hs i
  have hd := cycleCorner_distinct i
  exact ⟨i,hd.1,hd.2.1,hd.2.2,hc.1.trans h0,hc.2.trans h1⟩

end Graham
