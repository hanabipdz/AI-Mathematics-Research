import GrahamR.Walk

namespace GrahamR
set_option maxHeartbeats 8000000

def walkAxis (j : Fin 6) : Fin 3 := ⟨j.val % 3, by omega⟩

abbrev EdgeChoices := Fin 3 → Bool → Fin 4 × Fin 4

/-- The two directed edge pairs used to read the mixed unit entries of a code.
    The last axis has equal endpoints. -/
def transitionLabel (q : EdgeChoices) (j : Fin 6) (exit reverse : Bool) :
    Fin 3 → Fin 4 × Fin 4 := fun a =>
  let i := walkAxis j
  let k := walkAxis (j+1)
  let first := if exit then i else k
  let second := if exit then k else i
  let pat := if exit then walkPattern j else walkPattern (j+1)
  let e := q a (pat a)
  if a = first then e
  else if a = second then (if reverse then (e.2,e.1) else e)
  else (e.1,e.1)

/-- The two mixed entries agree on consecutive exits and entries. -/
theorem transition_direct (q : EdgeChoices) (j : Fin 6) (a : Fin 3) :
    Aligned (transitionLabel q j true false a).1 (transitionLabel q j true false a).2
      (transitionLabel q j false false a).1 (transitionLabel q j false false a).2 := by
  unfold Aligned
  fin_cases j <;> fin_cases a <;>
    first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩

theorem transition_reverse (q : EdgeChoices) (j : Fin 6) (a : Fin 3) :
    Aligned (transitionLabel q j true true a).1 (transitionLabel q j true true a).2
      (transitionLabel q j false true a).2 (transitionLabel q j false true a).1 := by
  unfold Aligned
  fin_cases j <;> fin_cases a <;>
    first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩

def labelColor (C : (Fin 3 → Fin 4) → (Fin 3 → Fin 4) → Bool)
    (l : Fin 3 → Fin 4 × Fin 4) : Bool :=
  C (fun a => (l a).1) (fun a => (l a).2)

def LabelStable (C : (Fin 3 → Fin 4) → (Fin 3 → Fin 4) → Bool) : Prop :=
  ∀ a b c d, (∀ i, Aligned (a i) (b i) (c i) (d i)) → C a b = C c d

theorem transition_colors {C : (Fin 3 → Fin 4) → (Fin 3 → Fin 4) → Bool}
    (hs : ∀ a b, C a b = C b a) (ht : LabelStable C)
    (q : EdgeChoices) (j : Fin 6) :
    labelColor C (transitionLabel q j true false) =
        labelColor C (transitionLabel q j false false) ∧
    labelColor C (transitionLabel q j true true) =
        labelColor C (transitionLabel q j false true) := by
  constructor
  · exact ht _ _ _ _ (transition_direct q j)
  · unfold labelColor
    exact (ht _ _ _ _ (transition_reverse q j)).trans (hs _ _)

end GrahamR
