import GrahamR.Extraction
import Graham.IncidentEdges

namespace GrahamR
open Graham
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Labels := Fin 3 → Fin 4

def AxisColour (F : Labels → Labels → Bool) (i : Fin 3)
    (a b : Fin 4) : Bool :=
  F (Function.update (fun _ => 0) i a) (Function.update (fun _ => 0) i b)

def LabelAlignment (F : Labels → Labels → Bool) : Prop :=
  ∀ a b c d, (∀ i, Aligned (a i) (b i) (c i) (d i)) → F a b = F c d

theorem axis_edge_of_colour (C : Fin 4 → Fin 4 → Bool) (hs : SymColor C)
    (hn : ¬ Mono C 0 1 2 3) (b : Bool) :
    ∃ u v : Fin 4, u ≠ v ∧ C u v = b := by
  obtain ⟨i,h0,h1⟩ := tailCycle_mixed C hs hn
  have hi : ∀ j : Fin 6, tailCycleCenter j ≠ tailCycleLeft j ∧
      tailCycleCenter j ≠ tailCycleRight j := by decide
  cases b
  · exact ⟨_, _, (hi i).1, h0⟩
  · exact ⟨_, _, (hi i).2, h1⟩

def unitIndex (i : Fin 3) : Fin 13 := ⟨i.val, by omega⟩

theorem unit_directions : ∀ i : Fin 3,
    minusTail (baseDirs.getD (unitIndex i).val 0) = (fun _ => false) ∧
    plusTail (baseDirs.getD (unitIndex i).val 0) = (fun j => decide (j = i)) := by
  native_decide

def pickedColour (F : Labels → Labels → Bool) (q : TailPick) :
    Tail → Tail → Bool :=
  fun u v => F (fun i => q i (u i)) (fun i => q i (v i))

theorem pickedColour_unit (F : Labels → Labels → Bool) (hF : LabelAlignment F)
    (q : TailPick) (i : Fin 3) :
    sampleBase (pickedColour F q) (unitIndex i) =
      AxisColour F i (q i false) (q i true) := by
  unfold sampleBase
  dsimp only
  rw [(unit_directions i).1, (unit_directions i).2]
  unfold pickedColour AxisColour
  apply hF
  intro j
  by_cases h : j = i
  · subst j
    right
    simp
  · left
    constructor
    · simp [h]
    · simp [Function.update_of_ne h]

theorem pickedColour_stable (F : Labels → Labels → Bool) (hF : LabelAlignment F)
    (q : TailPick) (u v w z : Tail) (h : diff u v = diff w z) :
    pickedColour F q u v = pickedColour F q w z := by
  apply hF
  intro i
  rcases bool_diff_aligned _ _ _ _ (congrFun h i) with hi|hi
  · exact Or.inl ⟨congrArg (q i) hi.1, congrArg (q i) hi.2⟩
  · exact Or.inr ⟨congrArg (q i) hi.1, congrArg (q i) hi.2⟩

/-- Choose oriented physical edges so that the three unit colours are
    100. The resulting internal colouring has one of the 1024 codes. -/
theorem normalized_internal (F : Labels → Labels → Bool)
    (hs : SymColor F) (ha : LabelAlignment F)
    (hn : ∀ i, ¬ Mono (AxisColour F i) 0 1 2 3) :
    ∃ q : TailPick, (∀ i, Function.Injective (q i)) ∧
    ∃ g : ℕ, 1024 ≤ g ∧ g < 2048 ∧
      ∀ u v : Tail, u ≠ v → pickedColour F q u v = baseColor g (diff u v) := by
  classical
  have hsym (i : Fin 3) : SymColor (AxisColour F i) :=
    fun a b => hs _ _
  have hex (i : Fin 3) : ∃ a b : Fin 4, a ≠ b ∧
      AxisColour F i a b = decide (i = 0) :=
    axis_edge_of_colour _ (hsym i) (hn i) _
  choose a b hab hc using hex
  let q : TailPick := fun i t => if t then b i else a i
  have hq (i : Fin 3) : Function.Injective (q i) := by
    intro s t h
    cases s <;> cases t
    · rfl
    · exact (hab i (by simpa [q] using h)).elim
    · exact (hab i (by simpa [q] using h.symm)).elim
    · rfl
  have hu (i : Fin 3) :
      sampleBase (pickedColour F q) (unitIndex i) = decide (i = 0) := by
    rw [pickedColour_unit F ha]
    exact hc i
  have hcs : ∀ u v, pickedColour F q u v = pickedColour F q v u :=
    fun u v => hs _ _
  obtain ⟨g,hg,hg',hh⟩ := internal_table_exists hcs
    (pickedColour_stable F ha q)
    (show sampleBase (pickedColour F q) 0 = true from hu 0)
    (show sampleBase (pickedColour F q) 1 = false from hu 1)
    (show sampleBase (pickedColour F q) 2 = false from hu 2)
  exact ⟨q,hq,g,hg,hg',hh⟩

end GrahamR
