import Graham.FurukawaSeedCheck
import Mathlib.Data.Fin.Tuple.Sort

namespace GrahamFurukawa
open Graham

def axis (i : Fin 6) : Vector := fun j => if j = i then 1 else 0

def permVec (e : Equiv.Perm (Fin 6)) (v : Vector) : Vector :=
  fun j => v (e.symm j)

def permWord (e : Equiv.Perm (Fin 6)) (x : Word 6) : Word 6 :=
  fun j => x (e.symm j)

def paint (b x : Bool) : Bool := if b then !x else x

theorem paint_injective (b : Bool) : Function.Injective (paint b) := by
  cases b <;> intro x y h <;> cases x <;> cases y <;> simp_all [paint]

theorem permVec_axis (e : Equiv.Perm (Fin 6)) (i : Fin 6) :
    permVec e (axis i) = axis (e i) := by
  funext j
  simp [permVec, axis, Equiv.symm_apply_eq]

theorem permWord_injective (e : Equiv.Perm (Fin 6)) :
    Function.Injective (permWord e) := by
  intro x y h
  funext i
  have hh := congrFun h (e i)
  simpa [permWord] using hh

theorem permWord_rect (e : Equiv.Perm (Fin 6)) {a b c d : Word 6}
    (h : Rect a b c d) : Rect (permWord e a) (permWord e b)
      (permWord e c) (permWord e d) := by
  have hi := permWord_injective e
  refine ⟨fun hh => h.1 (hi hh), fun hh => h.2.1 (hi hh),
    fun hh => h.2.2.1 (hi hh), fun hh => h.2.2.2.1 (hi hh),
    fun hh => h.2.2.2.2.1 (hi hh), fun hh => h.2.2.2.2.2.1 (hi hh), ?_⟩
  intro i
  exact h.2.2.2.2.2.2 (e.symm i)

theorem direction_perm (e : Equiv.Perm (Fin 6)) (x y : Word 6) :
    direction (permWord e x) (permWord e y) = permVec e (direction x y) := rfl

def permColor (e : Equiv.Perm (Fin 6)) (b : Bool) (c : VectorColor) : VectorColor :=
  fun v => paint b (c (permVec e v))

theorem permColor_even (e : Equiv.Perm (Fin 6)) (b : Bool) {c : VectorColor}
    (hc : EvenColor c) : EvenColor (permColor e b c) := by
  intro v
  change paint b (c (- permVec e v)) = paint b (c (permVec e v))
  rw [hc]

theorem mono_of_permColor {c : VectorColor} (e : Equiv.Perm (Fin 6)) (b : Bool)
    (h : HasMonoRect (vectorColor (permColor e b c))) :
    HasMonoRect (vectorColor c) := by
  obtain ⟨a,d,x,y,hr,hm⟩ := h
  have he (u v : Word 6) : vectorColor (permColor e b c) u v =
      paint b (vectorColor c (permWord e u) (permWord e v)) := rfl
  refine ⟨permWord e a, permWord e d, permWord e x, permWord e y,
    permWord_rect e hr, ?_⟩
  simp only [Mono, he] at hm
  exact ⟨paint_injective b hm.1, paint_injective b hm.2.1,
    paint_injective b hm.2.2.1, paint_injective b hm.2.2.2.1,
    paint_injective b hm.2.2.2.2⟩

def UnitSorted (u : Fin 6 → Bool) : Prop :=
  ∀ i j, i ≤ j → u i = true → u j = true

theorem normalize_units (u : Fin 6 → Bool) :
    ∃ (e : Equiv.Perm (Fin 6)) (b : Bool),
      UnitSorted (fun i => paint b (u (e i))) ∧ paint b (u (e 2)) = false := by
  let f : Fin 6 → ℕ := fun i => if u i then 1 else 0
  let p := Tuple.sort f
  have hm : Monotone (f ∘ p) := Tuple.monotone_sort f
  have hu {i j : Fin 6} (hij : i ≤ j) (hi : u (p i) = true) : u (p j) = true := by
    have hh := hm hij
    change (if u (p i) then 1 else 0) ≤ (if u (p j) then 1 else 0) at hh
    cases hj : u (p j) <;> simp_all
  by_cases h : u (p 2) = true
  · refine ⟨Fin.revPerm.trans p, true, ?_, ?_⟩
    · intro i j hij hi
      change paint true (u (p j.rev)) = true
      have hj : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
      change paint true (u (p i.rev)) = true at hi
      cases hq : u (p j.rev)
      · simp [paint]
      · have ht := hu hj hq
        simp [paint, ht] at hi
    · change paint true (u (p (3 : Fin 6))) = false
      have hh := hu (show (2 : Fin 6) ≤ 3 by decide) h
      simp [paint, hh]
  · have hf : u (p 2) = false := Bool.eq_false_iff.mpr h
    refine ⟨p, false, ?_, ?_⟩
    · intro i j hij hi
      exact hu hij hi
    · simpa [paint] using hf

end GrahamFurukawa

#print axioms GrahamFurukawa.normalize_units
#print axioms GrahamFurukawa.mono_of_permColor
