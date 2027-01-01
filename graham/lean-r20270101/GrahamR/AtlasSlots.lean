import GrahamR.AtlasCounting

namespace GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev PhysicalTriple := Fin 3 → Fin 6

def tripleKey {col : Fin 3 → Fin 6 → Bool} {j : Fin 6} (t : Triple col j) :
    PhysicalTriple := fun i => (t i).val

def choiceKey (col : Fin 3 → Fin 6 → Bool) (q : Choices col) (j : Fin 6) :
    PhysicalTriple := tripleKey (((choiceSplit col j) q).1)

theorem choiceKey_value (col : Fin 3 → Fin 6 → Bool) (q : Choices col)
    (j : Fin 6) (i : Fin 3) :
    choiceKey col q j i = if walkPattern j i then (q i).2.val else (q i).1.val := by
  exact boolSplit_value (A := Edge col i) (fun _ e => e.val) (walkPattern j i) (q i)

theorem walk_pattern_change : ∀ j : Fin 6, ∀ i : Fin 3,
    (walkPattern j i ≠ walkPattern (j+1) i) ↔ i = walkAxis (j+2) := by
  decide

theorem choiceKey_same (col : Fin 3 → Fin 6 → Bool) (q : Choices col)
    (j : Fin 6) (i : Fin 3) (hi : i ≠ walkAxis (j+2)) :
    choiceKey col q (j+1) i = choiceKey col q j i := by
  have hp : walkPattern j i = walkPattern (j+1) i := by
    by_contra hn
    exact hi ((walk_pattern_change j i).mp hn)
  rw [choiceKey_value, choiceKey_value, hp]

theorem choiceKey_changed (col : Fin 3 → Fin 6 → Bool) (q : Choices col)
    (j : Fin 6) : choiceKey col q (j+1) (walkAxis (j+2)) ≠
      choiceKey col q j (walkAxis (j+2)) := by
  let i := walkAxis (j+2)
  have hp : walkPattern j i ≠ walkPattern (j+1) i :=
    (walk_pattern_change j i).mpr rfl
  have hn : (q i).1.val ≠ (q i).2.val := by
    intro h
    have hf : col i (q i).1.val = false := (q i).1.property
    have ht : col i (q i).2.val = true := (q i).2.property
    rw [h, ht] at hf
    contradiction
  change choiceKey col q (j+1) i ≠ choiceKey col q j i
  rw [choiceKey_value, choiceKey_value]
  cases h : walkPattern j i <;> cases h' : walkPattern (j+1) i
  · exact (hp (h.trans h'.symm)).elim
  · simpa only [h,h',Bool.false_eq_true, ↓reduceIte] using hn.symm
  · simpa only [h,h',Bool.false_eq_true, ↓reduceIte] using hn
  · exact (hp (h.trans h'.symm)).elim

/-- One step and the triple of physical edges used at that step. -/
abbrev SingleSlot := Bool × Fin 6 × PhysicalTriple

/-- Two consecutive steps share two physical edges and change the third. -/
abbrev JointSlot := (j : Fin 6) × (k : PhysicalTriple) × {v : Fin 6 // v ≠ k (walkAxis (j+2))}

def jointNext (s : JointSlot) : PhysicalTriple :=
  fun i => if i = walkAxis (s.1+2) then s.2.2.val else s.2.1 i

def choiceJointSlot (col : Fin 3 → Fin 6 → Bool) (q : Choices col) (j : Fin 6) :
    JointSlot := ⟨j,choiceKey col q j,⟨choiceKey col q (j+1) (walkAxis (j+2)),choiceKey_changed col q j⟩⟩

theorem choiceJointSlot_next (col : Fin 3 → Fin 6 → Bool) (q : Choices col) (j : Fin 6) :
    jointNext (choiceJointSlot col q j) = choiceKey col q (j+1) := by
  funext i
  by_cases hi : i = walkAxis (j+2)
  · subst i
    simp [jointNext, choiceJointSlot]
  · simp only [jointNext, choiceJointSlot, hi, ↓reduceIte]
    exact (choiceKey_same col q j i hi).symm

theorem singleSlot_card : Fintype.card SingleSlot = 2592 := by
  simp only [SingleSlot, PhysicalTriple, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fun]
  decide

theorem jointSlot_card : Fintype.card JointSlot = 6480 := by
  classical
  have hv (j : Fin 6) (k : PhysicalTriple) :
      Fintype.card {v : Fin 6 // v ≠ k (walkAxis (j+2))} = 5 := by
    simp [Fintype.card_subtype_compl]
  simp only [JointSlot, Fintype.card_sigma, hv, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, PhysicalTriple, Fintype.card_fun, nsmul_eq_mul]
  decide

theorem markedSlot_card : Fintype.card (Fin 6 × PhysicalTriple) = 1296 := by
  simp only [PhysicalTriple, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  decide

end
end GrahamR
