import Tree3TerminalSplit

/-! Internal vertices of an S3,F(0,2,2)-free tree form a single
chain. The side leaves at each nonterminal internal vertex are unique. -/
set_option maxHeartbeats 4000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3.RootedTree

def Internal (T : RootedTree) (u : Fin T.n) : Prop :=
  ∃ v, Ancestor T u v ∧ u ≠ v

theorem internal_iff_not_leaf (T : RootedTree) (u : Fin T.n) :
    T.Internal u ↔ ¬ T.Leaf u := by
  classical
  constructor
  · rintro ⟨v,hv,hn⟩ hl
    exact hn (hl v hv).symm
  · intro hn
    by_contra hi
    apply hn
    intro v hv
    by_contra he
    exact hi ⟨v,hv,Ne.symm he⟩

noncomputable def spine (T : RootedTree) : Finset (Fin T.n) :=
  Finset.univ.filter T.Internal

theorem mem_spine (T : RootedTree) (u : Fin T.n) :
    u ∈ T.spine ↔ T.Internal u := by
  classical
  simp [spine]

theorem spine_chain (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 0 2 2).tree T) :
    ∀ u ∈ T.spine, ∀ v ∈ T.spine, (Ancestor T u v ↔ u.val ≤ v.val) := by
  intro u hu v hv
  exact T.val_iff_of_comparable
    (T.internal_vertices_comparable_of_noF022 hf
      ((T.mem_spine _).mp hu) ((T.mem_spine _).mp hv))

theorem parent_mem_spine (T : RootedTree) (v : Fin T.n) (hv : v ≠ T.root) :
    T.parent v ∈ T.spine := by
  apply (T.mem_spine _).mpr
  exact ⟨v,T.parent_ancestor v,T.child_parent_ne hv⟩

theorem leaf_children_unique (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T) {w a x y : Fin T.n}
    (ha : a ∈ T.children w) (hx : x ∈ T.children w)
    (hy : y ∈ T.children w) (hi : T.Internal a)
    (hxl : T.Leaf x) (hyl : T.Leaf y) : x = y := by
  classical
  have hax : a ≠ x := by
    intro he
    apply (T.internal_iff_not_leaf a).mp hi
    rw [he]
    exact hxl
  have hay : a ≠ y := by
    intro he
    apply (T.internal_iff_not_leaf a).mp hi
    rw [he]
    exact hyl
  rw [T.children_pair_eq hs ha hx hax] at hy
  have hh : y = a ∨ y = x := by simpa using hy
  rcases hh with hh|hh
  · exact False.elim (hay hh.symm)
  · exact hh.symm

-- Any vertex off the spine is a leaf attached to a spine vertex,
-- except for the single-vertex tree.
theorem off_spine (T : RootedTree) {u : Fin T.n} (hu : u ∉ T.spine)
    (hn : u ≠ T.root) : T.Leaf u ∧ T.parent u ∈ T.spine := by
  have hl : T.Leaf u := by
    by_contra hh
    exact hu ((T.mem_spine _).mpr ((T.internal_iff_not_leaf _).mpr hh))
  exact ⟨hl,T.parent_mem_spine u hn⟩

end WeakTree3.RootedTree
