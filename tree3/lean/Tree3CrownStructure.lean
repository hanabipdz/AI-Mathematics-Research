import Tree3BroomBound

/-! S3 and F(0,3,1) force every first branching vertex to
have a binary crown of height at most two. -/
set_option maxHeartbeats 3000000
attribute [local instance] Classical.propDecidable
namespace WeakTree3.RootedTree

theorem F031_of_chain (T : RootedTree) {w a b c : Fin T.n}
    (hw : T.Branch w) (hwa : Ancestor T w a) (nwa : w ≠ a)
    (hab : Ancestor T a b) (nab : a ≠ b)
    (hbc : Ancestor T b c) (nbc : b ≠ c) :
    Embeds (Shape.fork 0 3 1).tree T := by
  obtain ⟨z,nwz,haz⟩ := T.branch_opposite hw hwa
  have hbz := lca_extend_left haz nwa hab
  have hac := T.ancestor_trans hab hbc
  have hcz := lca_extend_left haz nwa hac
  have hwb := T.ancestor_trans hwa hab
  have hwc := T.ancestor_trans hwa hac
  have h1 := strict_ancestor_val T hwa nwa
  have h2 := strict_ancestor_val T hab nab
  have h3 := strict_ancestor_val T hbc nbc
  have naz := incomp_ne (proper_lca_incomp haz nwa nwz)
  have nbz := incomp_ne (proper_lca_incomp hbz
    (by intro he; have := congrArg Fin.val he; omega) nwz)
  have ncz := incomp_ne (proper_lca_incomp hcz
    (by intro he; have := congrArg Fin.val he; omega) nwz)
  let f : Fin (Shape.fork 0 3 1).size → Fin T.n := (fun i => (if i.val = 0 then w else (if i.val = 1 then a else (if i.val = 2 then b else (if i.val = 3 then c else z)))))
  apply embeds_of_order_and_incomp f
  · intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> simp_all [f,ne_comm] <;> omega
  · intro i j hij
    have hh := (Shape.ancestor_iff (Shape.fork 0 3 1) i j).mp hij
    fin_cases i <;> fin_cases j <;> simp [Shape.rel] at hh <;>
      simp_all [f,T.ancestor_refl,hwa,hab,hbc,hac,hwb,hwc,haz.2.1]
  · intro p i j hl hn
    rcases Shape.fork_lca_cases p i j hl with ⟨hz,hh⟩|⟨hz,hh⟩|⟨hz,hi,hj⟩
    · exact False.elim (hn.1 ((Shape.ancestor_iff _ _ _).mpr hh))
    · exact False.elim (hn.2 ((Shape.ancestor_iff _ _ _).mpr hh))
    · fin_cases p <;> fin_cases i <;> fin_cases j <;>
        simp [Shape.rel] at hz hi hj <;>
        simp_all [f,haz,hbz,hcz,lca_symm haz,lca_symm hbz,lca_symm hcz]

theorem F121_of_chain (T : RootedTree) {w a b : Fin T.n}
    (hw : T.Branch w) (hw0 : w ≠ T.root)
    (hwa : Ancestor T w a) (nwa : w ≠ a)
    (hab : Ancestor T a b) (nab : a ≠ b) :
    Embeds (Shape.fork 1 2 1).tree T := by
  obtain ⟨z,nwz,haz⟩ := T.branch_opposite hw hwa
  have hbz := lca_extend_left haz nwa hab
  have hrw := T.root_ancestor w
  have hra := T.ancestor_trans hrw hwa
  have hrb := T.ancestor_trans hra hab
  have hrz := T.ancestor_trans hrw haz.2.1
  have hwb := T.ancestor_trans hwa hab
  have h1 := strict_ancestor_val T hrw (Ne.symm hw0)
  have h2 := strict_ancestor_val T hwa nwa
  have h3 := strict_ancestor_val T hab nab
  have naz := incomp_ne (proper_lca_incomp haz nwa nwz)
  have nbz := incomp_ne (proper_lca_incomp hbz
    (by intro he; have := congrArg Fin.val he; omega) nwz)
  have hrz' := strict_ancestor_val T hrw (Ne.symm hw0)
  let f : Fin (Shape.fork 1 2 1).size → Fin T.n := (fun i => (if i.val = 0 then T.root else (if i.val = 1 then w else (if i.val = 2 then a else (if i.val = 3 then b else z)))))
  apply embeds_of_order_and_incomp f
  · intro i j he
    apply Fin.ext
    have hh := congrArg Fin.val he
    have hz := strict_ancestor_val T haz.2.1 nwz
    fin_cases i <;> fin_cases j <;> simp_all [f,ne_comm] <;> omega
  · intro i j hij
    have hh := (Shape.ancestor_iff (Shape.fork 1 2 1) i j).mp hij
    fin_cases i <;> fin_cases j <;> simp [Shape.rel] at hh <;>
      simp_all [f,T.ancestor_refl,hrw,hra,hrb,hrz,hwa,hab,hwb,haz.2.1]
  · intro p i j hl hn
    rcases Shape.fork_lca_cases p i j hl with ⟨hz,hh⟩|⟨hz,hh⟩|⟨hz,hi,hj⟩
    · exact False.elim (hn.1 ((Shape.ancestor_iff _ _ _).mpr hh))
    · exact False.elim (hn.2 ((Shape.ancestor_iff _ _ _).mpr hh))
    · fin_cases p <;> fin_cases i <;> fin_cases j <;>
        simp [Shape.rel] at hz hi hj <;>
        simp_all [f,haz,hbz,lca_symm haz,lca_symm hbz]

theorem nonroot_branch_desc_leaf (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 1 2 1).tree T) {w u : Fin T.n}
    (hw : T.Branch w) (hw0 : w ≠ T.root) (hwu : Ancestor T w u)
    (nwu : w ≠ u) : T.Leaf u := by
  intro v huv
  by_contra hn
  exact hf (T.F121_of_chain hw hw0 hwu nwu huv (Ne.symm hn))

theorem child_on_path (T : RootedTree) {w v : Fin T.n}
    (hwv : Ancestor T w v) (hn : w ≠ v) :
    ∃ a, a ∈ T.children w ∧ Ancestor T a v := by
  classical
  have aux : ∀ n : Nat, ∀ v : Fin T.n, v.val = n →
      Ancestor T w v → w ≠ v → ∃ a, a ∈ T.children w ∧ Ancestor T a v := by
    intro n
    exact Nat.strongRecOn n (fun n ih => by
      intro v hv hwv hn
      have hv0 : v.val ≠ 0 := by
        have hh := strict_ancestor_val T hwv hn
        omega
      by_cases he : T.parent v = w
      · have hv' : v ≠ T.root := fun h => hv0 (congrArg Fin.val h)
        exact ⟨v,(T.mem_children v w).mpr ⟨hv',he⟩,T.ancestor_refl _⟩
      · have hp := T.ancestor_to_parent hwv hn
        obtain ⟨a,ha,hav⟩ := ih (T.parent v).val (by have := T.decreases v hv0; omega)
          (T.parent v) rfl hp (Ne.symm he)
        exact ⟨a,ha,T.ancestor_trans hav (T.parent_ancestor v)⟩
    )
  exact aux _ v rfl hwv hn

theorem branch_child_pair (T : RootedTree) {w : Fin T.n} (hw : T.Branch w) :
    ∃ a b, a ∈ T.children w ∧ b ∈ T.children w ∧ a ≠ b := by
  obtain ⟨u,v,hwu,hwv,hl⟩ := hw
  obtain ⟨a,ha,hau⟩ := T.child_on_path hl.1 hwu
  obtain ⟨b,hb,hbv⟩ := T.child_on_path hl.2.1 hwv
  refine ⟨a,b,ha,hb,?_⟩
  intro he
  have haw : Ancestor T a w := hl.2.2 a hau (by rw [he]; exact hbv)
  have ha0 := (T.mem_children a w).mp ha
  have hwa : Ancestor T w a := by
    rw [← ha0.2]
    exact T.parent_ancestor a
  have he' := T.ancestor_antisymm hwa haw
  exact T.child_parent_ne ha0.1 (ha0.2.trans he')

theorem child_desc_leaf (T : RootedTree)
    (hf : ¬ Embeds (Shape.fork 0 3 1).tree T) {w a u : Fin T.n}
    (hw : T.Branch w) (ha : a ∈ T.children w) (hau : Ancestor T a u)
    (hna : u ≠ a) : T.Leaf u := by
  intro v huv
  by_contra hn
  obtain ⟨ha0,hpa⟩ := (T.mem_children a w).mp ha
  have hwa : Ancestor T w a := by rw [← hpa]; exact T.parent_ancestor a
  have hwa' : w ≠ a := by
    intro he
    exact T.child_parent_ne ha0 (hpa.trans he)
  exact hf (T.F031_of_chain hw hwa hwa' hau (Ne.symm hna) huv (Ne.symm hn))

theorem child_desc_card (T : RootedTree)
    (hs : ¬ Embeds Shape.star3.tree T)
    (hf : ¬ Embeds (Shape.fork 0 3 1).tree T) {w a : Fin T.n}
    (hw : T.Branch w) (ha : a ∈ T.children w) :
    (Finset.univ.filter (fun u => Ancestor T a u)).card ≤ 3 := by
  classical
  let A := Finset.univ.filter (fun u => Ancestor T a u)
  have hsub : A ⊆ insert a (T.children a) := by
    intro u hu
    have hau : Ancestor T a u := (Finset.mem_filter.mp hu).2
    by_cases he : u = a
    · simp [he]
    · apply Finset.mem_insert_of_mem
      have hau' := T.ancestor_to_parent hau (Ne.symm he)
      have hwa : Ancestor T w a := by
        rw [← ((T.mem_children a w).mp ha).2]
        exact T.parent_ancestor a
      have hwa' : w ≠ a := by
        obtain ⟨ha0,hpa⟩ := (T.mem_children a w).mp ha
        intro he
        exact T.child_parent_ne ha0 (hpa.trans he)
      have hp : T.parent u = a := by
        by_contra hn
        have hu0 : u.val ≠ 0 := by
          have h := strict_ancestor_val T hau (Ne.symm he)
          omega
        have hpu := T.parent_ancestor u
        exact hf (T.F031_of_chain hw hwa hwa' hau' (Ne.symm hn) hpu
          (T.child_parent_ne (fun hh => hu0 (congrArg Fin.val hh))))
      exact (T.mem_children u a).mpr
        ⟨(by intro hh
             have hv := T.ancestor_le hau
             have ha' := strict_ancestor_val T
               (show Ancestor T w a from by
                 rw [← ((T.mem_children a w).mp ha).2]
                 exact T.parent_ancestor a)
               (by intro he
                   obtain ⟨ha0,hpa⟩ := (T.mem_children a w).mp ha
                   exact T.child_parent_ne ha0 (hpa.trans he))
             have he' := congrArg Fin.val hh
             change u.val = 0 at he'
             omega),hp⟩
  have hh := Finset.card_le_card hsub
  have hi := Finset.card_insert_le a (T.children a)
  have hc := T.children_card_le_two hs a
  change A.card ≤ 3
  omega

end WeakTree3.RootedTree
