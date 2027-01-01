import GrahamR.RepeatCycle

namespace GrahamR
open scoped BigOperators
set_option maxHeartbeats 4000000

def SingletonFiber {X C : Type*} (f : X → C) (x : X) : Prop :=
  ∀ y, f y = f x → y = x

/-- At most one exceptional point per value of the label. -/
theorem singleton_fiber_bound {X C : Type*} [Fintype X] [Fintype C]
    (f : X → C) :
    (by classical exact (Finset.univ.filter (SingletonFiber f)).card) ≤ Fintype.card C := by
  classical
  let e : {x : X // SingletonFiber f x} → C := fun x => f x.val
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    exact (y.property x.val h)
  have hh := Fintype.card_le_of_injective e he
  simpa only [Fintype.card_subtype] using hh

/-- The physical label consists of a step, three unordered edges and
    a normalized internal code. -/
abbrev ExceptionLabel := Fin 6 × (Fin 3 → Fin 6) × Fin 1024

theorem exceptionLabel_card : Fintype.card ExceptionLabel = 1327104 := by
  simp only [ExceptionLabel, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  norm_num

theorem exceptional_prefix_bound {X : Type*} [Fintype X] (f : X → ExceptionLabel) :
    (by classical exact (Finset.univ.filter (SingletonFiber f)).card) ≤ 1327104 := by
  rw [← exceptionLabel_card]
  exact singleton_fiber_bound f

/-- Nonexceptional equal labels give a second occurrence of the table. -/
theorem repeated_of_not_singleton {X C : Type*} {f : X → C} {x : X}
    (hx : ¬ SingletonFiber f x) : ∃ y, y ≠ x ∧ f y = f x := by
  classical
  unfold SingletonFiber at hx
  push_neg at hx
  obtain ⟨y,hy,hn⟩ := hx
  exact ⟨y,hn,hy⟩

end GrahamR
