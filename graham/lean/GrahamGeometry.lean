import GrahamDefs

/-! Geometric core: disjoint coordinate toggles in a cube form a coplanar rectangle. -/
namespace Graham

/-- Toggle the coordinates indicated by `S`. -/
def toggle {n : Nat} (x S : Q n) : Q n :=
  fun i => if S i then !(x i) else x i

/-- OR of two bit vectors. -/
def orBits {n : Nat} (S T : Q n) : Q n :=
  fun i => S i || T i

theorem coord_toggle_true {n : Nat} (x S : Q n) (i : Fin n) (h : S i = true) :
    coord (toggle x S) i = 1 - coord x i := by
  simp [coord, toggle, h]
  cases x i <;> norm_num

theorem coord_toggle_false {n : Nat} (x S : Q n) (i : Fin n) (h : S i = false) :
    coord (toggle x S) i = coord x i := by
  simp [coord, toggle, h]

theorem rectangle_coplanar {n : Nat} (x S T : Q n)
    (hST : ∀ i : Fin n, ¬ (S i = true ∧ T i = true)) :
    Coplanar4 x (toggle x S) (toggle x T) (toggle x (orBits S T)) := by
  refine ⟨1, 1, -1, by norm_num, ?_⟩
  intro i
  cases hs : S i <;> cases ht : T i <;> cases hx : x i
  · simp [coord, toggle, orBits, hs, ht, hx]
  · simp [coord, toggle, orBits, hs, ht, hx]
  · simp [coord, toggle, orBits, hs, ht, hx]
  · simp [coord, toggle, orBits, hs, ht, hx]
  · simp [coord, toggle, orBits, hs, ht, hx]
  · simp [coord, toggle, orBits, hs, ht, hx]
  · exact False.elim (hST i ⟨hs, ht⟩)
  · exact False.elim (hST i ⟨hs, ht⟩)

end Graham
