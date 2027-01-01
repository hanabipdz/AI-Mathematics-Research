import GrahamR.Normalize
import GrahamR.Transition
import Graham.TailNormalization

namespace GrahamR
open Graham
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def walkOrder (j : Fin 6) (k : Fin 3) : Fin 3 :=
  if k = 0 then walkAxis j else if k = 1 then walkAxis (j+2) else walkAxis (j+1)

def walkLocal (j : Fin 6) (i : Fin 3) : Fin 3 :=
  if i = walkAxis j then 0 else if i = walkAxis (j+2) then 1 else 2

theorem walkLocal_order : ∀ j k, walkLocal j (walkOrder j k) = k := by
  decide

theorem walkLocal_ne : ∀ j k i, i ≠ walkOrder j k → walkLocal j i ≠ k := by
  decide

theorem walk_flip_pattern : ∀ j k,
    recolor (decide (j.val % 2 = 1)) (walkPattern j (walkOrder j k)) = decide (k = 0) := by
  decide

def walkPicked (e : EdgeChoices) (j : Fin 6) (u : Tail) : Labels :=
  fun i => if u (walkLocal j i) then (e i (walkPattern j i)).2
    else (e i (walkPattern j i)).1

def walkColour (F : Labels → Labels → Bool) (e : EdgeChoices) (j : Fin 6) :
    Tail → Tail → Bool :=
  fun u v => recolor (decide (j.val % 2 = 1)) (F (walkPicked e j u) (walkPicked e j v))

theorem walkColour_stable (F : Labels → Labels → Bool) (ha : LabelAlignment F)
    (e : EdgeChoices) (j : Fin 6) (u v w z : Tail) (h : diff u v = diff w z) :
    walkColour F e j u v = walkColour F e j w z := by
  apply congrArg (recolor _)
  apply ha
  intro i
  rcases bool_diff_aligned _ _ _ _ (congrFun h (walkLocal j i)) with hh|hh
  · left
    exact ⟨congrArg (fun b => if b then (e i (walkPattern j i)).2 else (e i (walkPattern j i)).1) hh.1,
      congrArg (fun b => if b then (e i (walkPattern j i)).2 else (e i (walkPattern j i)).1) hh.2⟩
  · right
    exact ⟨congrArg (fun b => if b then (e i (walkPattern j i)).2 else (e i (walkPattern j i)).1) hh.1,
      congrArg (fun b => if b then (e i (walkPattern j i)).2 else (e i (walkPattern j i)).1) hh.2⟩

theorem walkColour_unit (F : Labels → Labels → Bool) (ha : LabelAlignment F)
    (e : EdgeChoices) (j : Fin 6) (k : Fin 3) :
    sampleBase (walkColour F e j) (unitIndex k) =
      recolor (decide (j.val % 2 = 1))
        (AxisColour F (walkOrder j k) (e (walkOrder j k) (walkPattern j (walkOrder j k))).1
          (e (walkOrder j k) (walkPattern j (walkOrder j k))).2) := by
  unfold sampleBase
  dsimp only
  rw [(unit_directions k).1, (unit_directions k).2]
  unfold walkColour AxisColour
  congr 1
  apply ha
  intro i
  by_cases hi : i = walkOrder j k
  · subst i
    right
    simp [walkPicked, walkLocal_order]
  · left
    have hl := walkLocal_ne j k i hi
    simp [walkPicked, hl, Function.update_of_ne hi]

/-- Each step of the six-cycle admits the internal normalization used by
    the finite code graph, using the same physical edge choices. -/
theorem walk_tables (F : Labels → Labels → Bool) (hs : SymColor F)
    (ha : LabelAlignment F) (e : EdgeChoices)
    (he : ∀ i b, AxisColour F i (e i b).1 (e i b).2 = b) :
    ∃ g : Fin 6 → ℕ, (∀ j, 1024 ≤ g j ∧ g j < 2048) ∧
      ∀ j u v, u ≠ v → walkColour F e j u v = baseColor (g j) (diff u v) := by
  have hh (j : Fin 6) : ∃ g : ℕ, 1024 ≤ g ∧ g < 2048 ∧
      ∀ u v, u ≠ v → walkColour F e j u v = baseColor g (diff u v) := by
    have hu (k : Fin 3) : sampleBase (walkColour F e j) (unitIndex k) = decide (k = 0) := by
      rw [walkColour_unit F ha, he, walk_flip_pattern]
    have hc : ∀ u v, walkColour F e j u v = walkColour F e j v u :=
      fun u v => congrArg (recolor _) (hs _ _)
    exact internal_table_exists hc (walkColour_stable F ha e j)
      (show sampleBase (walkColour F e j) 0 = true from hu 0)
      (show sampleBase (walkColour F e j) 1 = false from hu 1)
      (show sampleBase (walkColour F e j) 2 = false from hu 2)
  choose g hg hg' hh' using hh
  exact ⟨g,fun j => ⟨hg j,hg' j⟩,hh'⟩

end GrahamR
