import GrahamR.Walk
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace GrahamR
open scoped BigOperators
set_option maxHeartbeats 4000000

def boolSplit (A : Bool → Type*) (b : Bool) :
    A false × A true ≃ A b × A (!b) := by
  cases b
  · exact Equiv.refl _
  · exact Equiv.prodComm _ _

def piPair {I : Type*} (A B : I → Type*) :
    ((i : I) → A i × B i) ≃ ((i : I) → A i) × ((i : I) → B i) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Edge (col : Fin 3 → Fin 6 → Bool) (i : Fin 3) (b : Bool) :=
  {e : Fin 6 // col i e = b}

abbrev Choices (col : Fin 3 → Fin 6 → Bool) :=
  (i : Fin 3) → Edge col i false × Edge col i true

abbrev Triple (col : Fin 3 → Fin 6 → Bool) (j : Fin 6) :=
  (i : Fin 3) → Edge col i (walkPattern j i)

abbrev OtherTriple (col : Fin 3 → Fin 6 → Bool) (j : Fin 6) :=
  (i : Fin 3) → Edge col i (!(walkPattern j i))

/-- Choosing both colours independently is equivalent to choosing the
    requested triple and the complementary triple. -/
def choiceSplit (col : Fin 3 → Fin 6 → Bool) (j : Fin 6) :
    Choices col ≃ Triple col j × OtherTriple col j :=
  (Equiv.piCongrRight (fun i => boolSplit (Edge col i) (walkPattern j i))).trans
    (piPair _ _)

theorem weighted_fiber_sum {Q T U : Type*} [Fintype Q] [Fintype T] [Fintype U]
    (e : Q ≃ T × U) (mark : T → Bool) :
    (∑ q : Q, if mark (e q).1 then Fintype.card T else 0) =
      Fintype.card Q * (Finset.univ.filter fun x => mark x = true).card := by
  classical
  calc
    _ = ∑ z : T × U, if mark z.1 then Fintype.card T else 0 :=
      e.sum_comp _
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.card_congr e, Fintype.card_prod]
      simp only
      have hh (x : T) : (∑ _y : U, if mark x then Fintype.card T else 0) =
          (if mark x then Fintype.card T else 0) * Fintype.card U := by
        simp [Nat.mul_comm]
      simp_rw [hh]
      rw [← Finset.sum_mul]
      have ht : (∑ x : T, if mark x then Fintype.card T else 0) =
          (Finset.univ.filter fun x => mark x = true).card * Fintype.card T := by
        rw [← Finset.sum_filter]
        simp
      rw [ht]
      ring

/-- The weighted walk inequality implies at least L distinct marked
    step-and-triple pairs, with no division or probability assumptions. -/
theorem marked_triple_count (col : Fin 3 → Fin 6 → Bool)
    [Nonempty (Choices col)] (mark : (j : Fin 6) → Triple col j → Bool)
    (L : ℕ)
    (h : ∀ q : Choices col, L ≤ ∑ j : Fin 6,
      if mark j ((choiceSplit col j) q).1 then Fintype.card (Triple col j) else 0) :
    L ≤ ∑ j : Fin 6, (Finset.univ.filter fun t => mark j t = true).card := by
  classical
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Choices col)))
    (fun q _ => h q)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  rw [Finset.sum_comm] at hh
  simp_rw [weighted_fiber_sum (choiceSplit col _) (mark _)] at hh
  rw [← Finset.mul_sum] at hh
  exact Nat.le_of_mul_le_mul_left hh (Fintype.card_pos_iff.mpr inferInstance)

end GrahamR
