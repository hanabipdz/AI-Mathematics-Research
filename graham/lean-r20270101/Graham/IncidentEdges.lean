import Graham.Geometry

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Graham

/-- The six edges of the tail rectangle in cyclic order. -/
def tailCycleEdge : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1),(0,2),(0,3),(1,3),(2,3),(1,2)]

def tailCycleCenter : Fin 6 → Fin 4 := ![0,0,3,3,2,1]
def tailCycleLeft : Fin 6 → Fin 4 := ![1,2,0,1,3,2]
def tailCycleRight : Fin 6 → Fin 4 := ![2,3,1,2,1,0]

def tailCycleColor (C : Fin 4 → Fin 4 → Bool) (i : Fin 6) : Bool :=
  C (tailCycleEdge i).1 (tailCycleEdge i).2

theorem tailCycle_adjacent (C : Fin 4 → Fin 4 → Bool) (hs : SymColor C)
    (i : Fin 6) :
    C (tailCycleCenter i) (tailCycleLeft i) = tailCycleColor C i ∧
      C (tailCycleCenter i) (tailCycleRight i) = tailCycleColor C (i+1) := by
  fin_cases i <;>
    simp [tailCycleCenter, tailCycleLeft, tailCycleRight, tailCycleColor, tailCycleEdge]
  all_goals first | exact hs _ _ | (constructor <;> exact hs _ _)

theorem tailCycle_transition (c : Fin 6 → Bool) (h : ∃ i, c i ≠ c 0) :
    ∃ i, c i = false ∧ c (i+1) = true := by
  have hh : ∀ f : Fin 6 → Bool, (∃ i, f i ≠ f 0) →
      ∃ i, f i = false ∧ f (i+1) = true := by native_decide
  exact hh c h

/-- A nonmonochromatic rectangle has a transition between two incident
    edges in the prescribed cycle. The index also supplies the six-way tag. -/
theorem tailCycle_mixed (C : Fin 4 → Fin 4 → Bool) (hs : SymColor C)
    (hn : ¬ Mono C 0 1 2 3) :
    ∃ i : Fin 6,
      C (tailCycleCenter i) (tailCycleLeft i) = false ∧
      C (tailCycleCenter i) (tailCycleRight i) = true := by
  have h : ∃ i, tailCycleColor C i ≠ tailCycleColor C 0 := by
    by_contra hh
    push_neg at hh
    have h1 := hh 1
    have h2 := hh 2
    have h3 := hh 3
    have h4 := hh 4
    have h5 := hh 5
    change C 0 2 = C 0 1 at h1
    change C 0 3 = C 0 1 at h2
    change C 1 3 = C 0 1 at h3
    change C 2 3 = C 0 1 at h4
    change C 1 2 = C 0 1 at h5
    exact hn ⟨h1.symm,h2.symm,h5.symm,h3.symm,h4.symm⟩
  obtain ⟨i,hi,hj⟩ := tailCycle_transition (tailCycleColor C) h
  exact ⟨i,(tailCycle_adjacent C hs i).1.trans hi,
    (tailCycle_adjacent C hs i).2.trans hj⟩

/-- A single global colour reversal, used for all three tail axes. -/
def recolor (flip c : Bool) : Bool := if flip then !c else c

theorem recolor_injective (flip : Bool) : Function.Injective (recolor flip) := by
  cases flip <;> intro a b h <;> cases a <;> cases b <;> simp_all [recolor]

theorem recolor_nonmono {C : Fin 4 → Fin 4 → Bool} (flip : Bool)
    (hn : ¬ Mono C 0 1 2 3) :
    ¬ Mono (fun a b => recolor flip (C a b)) 0 1 2 3 := by
  intro h
  exact hn ⟨recolor_injective flip h.1, recolor_injective flip h.2.1,
    recolor_injective flip h.2.2.1, recolor_injective flip h.2.2.2.1,
    recolor_injective flip h.2.2.2.2⟩

/-- Normalize the first edge, choose a zero edge in the second rectangle,
    and choose a common starting vertex for opposite edges in the third.
    The choices have at most 2 * 6 * 6 possibilities. -/
theorem normalize_tail_edges (c₀ : Bool) (C D : Fin 4 → Fin 4 → Bool)
    (hc : SymColor C) (hd : SymColor D)
    (hnc : ¬ Mono C 0 1 2 3) (hnd : ¬ Mono D 0 1 2 3) :
    ∃ flip : Bool, ∃ i j : Fin 6,
      recolor flip c₀ = true ∧
      recolor flip (tailCycleColor C i) = false ∧
      recolor flip (D (tailCycleCenter j) (tailCycleLeft j)) = false ∧
      recolor flip (D (tailCycleCenter j) (tailCycleRight j)) = true := by
  let f := !c₀
  let C' := fun a b => recolor f (C a b)
  let D' := fun a b => recolor f (D a b)
  have hc' : SymColor C' := fun a b => congrArg (recolor f) (hc a b)
  have hd' : SymColor D' := fun a b => congrArg (recolor f) (hd a b)
  obtain ⟨i,hi,_⟩ := tailCycle_mixed C' hc' (recolor_nonmono f hnc)
  obtain ⟨j,hj,hj'⟩ := tailCycle_mixed D' hd' (recolor_nonmono f hnd)
  refine ⟨f,i,j,?_,?_,hj,hj'⟩
  · cases c₀ <;> rfl
  · exact ((tailCycle_adjacent C' hc' i).1.symm.trans hi)

end Graham
