import Tree3Comb

/-! The path-three opening leaves trees of height at most two.
The vertex budget is the root plus the first and second layers. -/
set_option maxHeartbeats 4000000
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace WeakTree3.RootedTree

theorem children_disjoint (T : RootedTree) {a b : Fin T.n} (hn : a ≠ b) :
    Disjoint (T.children a) (T.children b) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact hn (((T.mem_children _ _).mp hu).2.symm.trans
    ((T.mem_children _ _).mp hv).2)

theorem children_union_card (T : RootedTree) (s : Finset (Fin T.n)) :
    (s.biUnion T.children).card = s.sum (fun u => (T.children u).card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hd : Disjoint (T.children a) (s.biUnion T.children) := by
      apply Finset.disjoint_left.mpr
      intro u hu hv
      obtain ⟨b,hb,hub⟩ := Finset.mem_biUnion.mp hv
      have hn : a ≠ b := fun he => ha (he ▸ hb)
      exact Finset.disjoint_left.mp (T.children_disjoint hn) hu hub
    rw [Finset.biUnion_insert,Finset.card_union_of_disjoint hd,ih,
      Finset.sum_insert ha]

theorem height_two_size (T : RootedTree)
    (hh : ∀ v, T.parent (T.parent v) = T.root) :
    T.n = 1+(T.children T.root).card+
      (T.children T.root).sum (fun u => (T.children u).card) := by
  classical
  let C := T.children T.root
  have hd : Disjoint C (C.biUnion T.children) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨a,ha,hua⟩ := Finset.mem_biUnion.mp hv
    have he : T.root = a :=
      (((T.mem_children _ _).mp hu).2).symm.trans
        ((T.mem_children _ _).mp hua).2
    exact ((T.mem_children _ _).mp ha).1 he.symm
  have hr : T.root ∉ C ∪ C.biUnion T.children := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact ((T.mem_children _ _).mp h).1 rfl
    · obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp h
      exact ((T.mem_children _ _).mp ha).1 rfl
  have he : insert T.root (C ∪ C.biUnion T.children) = Finset.univ := by
    ext v
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_univ,iff_true]
    rcases T.level_two_cover hh v with hv|hv|⟨ha,hv⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨T.parent v,ha,hv⟩))
  have hc := congrArg Finset.card he
  rw [Finset.card_insert_of_notMem hr,Finset.card_union_of_disjoint hd,
    T.children_union_card,Finset.card_univ,Fintype.card_fin] at hc
  change (T.children T.root).card + ((T.children T.root).sum (fun u => (T.children u).card)) + 1 = T.n at hc
  omega

theorem path3_free_size (T : RootedTree)
    (hp : ¬ Embeds (Shape.path 3).tree T) :
    T.n = 1+(T.children T.root).card+
      (T.children T.root).sum (fun u => (T.children u).card) :=
  T.height_two_size (T.parent_two_eq_root hp)

end WeakTree3.RootedTree
