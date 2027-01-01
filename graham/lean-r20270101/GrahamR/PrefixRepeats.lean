import GrahamR.WalkEmbedding

namespace GrahamR
open Graham
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev PhysicalEdge := {a : Fin 4 × Fin 4 // a.1 < a.2}

theorem physicalEdge_card : Fintype.card PhysicalEdge = 6 := by decide

def edgeNumber : PhysicalEdge ≃ Fin 6 :=
  Fintype.equivOfCardEq (by rw [physicalEdge_card, Fintype.card_fin])

theorem axis_sorted_edge (C : Fin 4 → Fin 4 → Bool) (hs : SymColor C)
    (hn : ¬ Mono C 0 1 2 3) (b : Bool) : ∃ e : PhysicalEdge, C e.val.1 e.val.2 = b := by
  obtain ⟨a,c,h,hc⟩ := axis_edge_of_colour C hs hn b
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨⟨(a,c),h⟩,hc⟩
  · exact ⟨⟨(c,a),h⟩,(hs c a).trans hc⟩

/-- All six normalized readings at one prefix. Each physical edge is
    oriented by the order on its two labels. -/
structure PrefixData (F : Labels → Labels → Bool) where
  edge : Fin 3 → Bool → PhysicalEdge
  edgeColour : ∀ i b, AxisColour F i (edge i b).val.1 (edge i b).val.2 = b
  code : Fin 6 → Fin 1024
  internal : ∀ j a b, a ≠ b →
    walkColour F (fun i c => (edge i c).val) j a b =
      baseColor (1024 + (code j).val) (diff a b)

theorem prefixData_exists (F : Labels → Labels → Bool) (hs : SymColor F)
    (ha : LabelAlignment F) (hn : ∀ i, ¬ Mono (AxisColour F i) 0 1 2 3) :
    Nonempty (PrefixData F) := by
  have hh (i : Fin 3) (b : Bool) : ∃ e : PhysicalEdge,
      AxisColour F i e.val.1 e.val.2 = b :=
    axis_sorted_edge _ (fun a c => hs _ _) (hn i) b
  choose e he using hh
  obtain ⟨g,hg,hi⟩ := walk_tables F hs ha (fun i b => (e i b).val) he
  let c (j : Fin 6) : Fin 1024 := ⟨g j - 1024, by have := hg j; omega⟩
  have hc (j : Fin 6) : 1024 + (c j).val = g j := by dsimp [c]; have := hg j; omega
  exact ⟨⟨e,he,c,fun j a b hab => by rw [hc]; exact hi j a b hab⟩⟩

def PrefixData.choices {F : Labels → Labels → Bool} (d : PrefixData F) : EdgeChoices :=
  fun i b => (d.edge i b).val

theorem PrefixData.choices_distinct {F : Labels → Labels → Bool} (d : PrefixData F) :
    ∀ i b, (d.choices i b).1 ≠ (d.choices i b).2 :=
  fun i b => ne_of_lt (d.edge i b).property

/-- This is the label counted in the exceptional-prefix bound. -/
def PrefixData.stepLabel {F : Labels → Labels → Bool} (d : PrefixData F)
    (j : Fin 6) : ExceptionLabel :=
  (j, fun i => edgeNumber (d.edge i (walkPattern j i)), d.code j)

theorem PrefixData.stepLabel_code {F G : Labels → Labels → Bool}
    (d : PrefixData F) (e : PrefixData G) (j : Fin 6)
    (h : d.stepLabel j = e.stepLabel j) : d.code j = e.code j :=
  congrArg (fun z : ExceptionLabel => z.2.2) h

theorem PrefixData.stepLabel_picked {F G : Labels → Labels → Bool}
    (d : PrefixData F) (e : PrefixData G) (j : Fin 6)
    (h : d.stepLabel j = e.stepLabel j) (t : Tail) :
    walkPicked d.choices j t = walkPicked e.choices j t := by
  funext i
  have hi := congrArg (fun z : ExceptionLabel => z.2.1 i) h
  have he : d.edge i (walkPattern j i) = e.edge i (walkPattern j i) :=
    edgeNumber.injective hi
  simp only [walkPicked, PrefixData.choices, he]

variable {X : Type*} [Fintype X] (F : X → Labels → Labels → Bool)
  (d : (x : X) → PrefixData (F x))

def prefixStepLabels (z : Fin 6 × X) : ExceptionLabel := (d z.2).stepLabel z.1

def exceptionalPrefix (x : X) : Bool :=
  decide (∃ j, SingletonFiber (prefixStepLabels F d) (j,x))

theorem exceptionalPrefix_bound :
    (Finset.univ.filter fun x => exceptionalPrefix F d x = true).card ≤ 1327104 := by
  classical
  let f := prefixStepLabels F d
  let P := {x : X // exceptionalPrefix F d x = true}
  have hp (x : P) : ∃ j, SingletonFiber f (j,x.val) := by
    simpa only [exceptionalPrefix, decide_eq_true_eq] using x.property
  let g : P → {z : Fin 6 × X // SingletonFiber f z} :=
    fun x => ⟨((hp x).choose,x.val),(hp x).choose_spec⟩
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : {z : Fin 6 × X // SingletonFiber f z} => z.val.2) h
  have hh := Fintype.card_le_of_injective g hg
  have hb := exceptional_prefix_bound f
  have hb' : Fintype.card {z : Fin 6 × X // SingletonFiber f z} ≤ 1327104 := by
    simpa only [Fintype.card_subtype] using hb
  simpa only [P, Fintype.card_subtype] using hh.trans hb'

theorem prefix_repeat {x : X} (hx : exceptionalPrefix F d x = false) (j : Fin 6) :
    ∃ y : X, y ≠ x ∧ (d y).stepLabel j = (d x).stepLabel j := by
  classical
  have hn : ¬ SingletonFiber (prefixStepLabels F d) (j,x) := by
    intro hh
    have : exceptionalPrefix F d x = true := by
      simp only [exceptionalPrefix, decide_eq_true_eq]
      exact ⟨j,hh⟩
    rw [hx] at this
    contradiction
  obtain ⟨⟨k,y⟩,hne,he⟩ := repeated_of_not_singleton hn
  have hk : k = j := congrArg (fun z : ExceptionLabel => z.1) he
  subst k
  refine ⟨y,?_,he⟩
  intro hy
  exact hne (by rw [hy])

end
end GrahamR
